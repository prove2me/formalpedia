-- Prove2me | solution 1 for Noncomputability.Advances.certificates_from_constructions
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:18:59.338654+00:00
-- url     : https://prove2.me/submissions/5b0471c2-47d8-4e0d-ab14-bfc830b79d68

import Definitions.hex_3f.hex_ca.Def_NCCode06
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Decay.Certificates -/
section
/-! # No complete semidecision for exponential decay

It suffices that a semidecision is sound below one and accepts every
base below some positive constant. Tensor powers amplify this one-sided
test. The same argument gives the sharp uniform estimation error.
-/
noncomputable section
namespace Noncomputability.Advances
open Filter

/-- A positive answer must imply decay. Completeness is needed only
for bases below η, which need not be computable. -/
def Probe : Prop :=
  ∃ (η : ℝ) (p : MatrixCode × Fraction → Prop), 0 < η ∧ REPred p ∧
    ∀ {d e : ℕ} (z : MatrixCode) (P : Bipartite d e), ProjectionInput z P →
      ∀ r : Fraction, 0 ≤ r.val →
        (projectionBase P r.val < η → p (z,r)) ∧ (p (z,r) → projectionBase P r.val < 1)

theorem no_probe (tests : HardTests) (entropy : EntropyConstruction) : ¬ Probe := by
  rintro ⟨η,p,hη,hp,test⟩
  apply no_nonnegative_lower tests entropy
  intro T x ht hx hn
  obtain ⟨z,S,hz,ok,formula⟩ := effective_projections ht.powers
  obtain ⟨u,hu,eq⟩ := Named.scale (Computable.succ.comp (Computable.snd (α := Stage)))
    (hx.comp Computable.fst)
  have check (i : Stage) (m : ℕ) :
      (Lambda (T i) (x i) ^ (m+1) < η → p (z (i,m),u (i,m))) ∧
      (p (z (i,m),u (i,m)) → Lambda (T i) (x i) ^ (m+1) < 1) := by
    have hv : 0 ≤ (u (i,m)).val := by
      rw [eq]
      exact mul_nonneg (Nat.cast_nonneg _) (hn i)
    have h := test _ _ (ok (i,m)) _ hv
    rw [formula,eq] at h
    simpa only [base_power (T i) (x i) (hn i) m] using h
  have re : REPred (fun a => p (z a,u a)) := Partrec.comp hp (hz.pair hu)
  refine (dovetail_re re).of_eq fun i => ?_
  rw [(decay_criterion (T i) (x i) (hn i)).1]
  constructor
  · rintro ⟨m,hm⟩
    by_contra! bad
    exact ((check i m).2 hm).not_ge (one_le_pow₀ bad)
  · intro h
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (base_pos (T i) (x i)).le h).comp
      (tendsto_add_atTop_nat 1)
    obtain ⟨m,hm⟩ := (t.eventually (gt_mem_nhds hη)).exists
    exact ⟨m,(check i m).1 hm⟩

theorem probe_of_estimator {ε : ℝ} (h : EstimatesBase ε) (he : ε < 1/2) : Probe := by
  obtain ⟨f,hf,err⟩ := h
  let small (_ : MatrixCode × Fraction) (y : Fraction) :=
    Part.assert (y.val < 1/2) fun _ => Part.some ()
  have hy : Named (fun a : (MatrixCode × Fraction) × Fraction => a.2.val) :=
    ⟨_,Computable.snd,fun _ => rfl⟩
  have hh : Named (fun _ : (MatrixCode × Fraction) × Fraction => (1:ℝ)/2) :=
    ⟨fun _ => (1,0,1), Computable.const _,fun _ => by norm_num [Fraction.val_eq]⟩
  have ht : Partrec₂ small := (hy.lt hh).to_re
  have re : REPred (fun a => ∃ y ∈ f a, y.val < 1/2) := by
    refine (hf.bind ht).dom_re.of_eq fun a => ?_
    simp [small, Part.dom_iff_mem,Part.mem_bind_iff,Part.mem_assert_iff]
  refine ⟨1/2-ε,_,sub_pos.mpr he,re,?_⟩
  intro d e z P hz r hr
  obtain ⟨y,hy,he⟩ := err z P hz r hr
  constructor
  · intro h
    exact ⟨y,hy,by linarith only [h,(abs_le.mp he).2]⟩
  · rintro ⟨v,hv,hv'⟩
    have eq := Part.mem_unique hy hv
    linarith only [‹ε < 1/2›,(abs_le.mp he).1,show y.val < 1/2 by rwa [eq]]

theorem half_estimator {ε : ℝ} (he : 1/2 ≤ ε) : EstimatesBase ε := by
  refine ⟨_,(Computable.const ((1,0,1) : Fraction)).partrec,?_⟩
  intro d e z P hz r _
  obtain ⟨lo,hi⟩ := projection_bounds hz.1 hz.2.1 r.val
  refine ⟨(1,0,1),Part.mem_some _,?_⟩
  have ht : Fraction.val (1,0,1) = 1/2 := by norm_num [Fraction.val_eq]
  rw [ht,abs_le]
  constructor <;> linarith

theorem certificates_from_constructions (tests : HardTests) (entropy : EntropyConstruction) :
    (¬ RecognizesBase (fun b => b < 1)) ∧
    (∀ b : ℚ, 0 < b → b < 1 → ¬ RecognizesBase (fun x => x ≤ (b : ℝ))) ∧
    (∀ ε : ℝ, EstimatesBase ε ↔ 1 / 2 ≤ ε) := by
  refine ⟨?_,?_,fun _ => ⟨fun h => le_of_not_gt fun he =>
    no_probe tests entropy (probe_of_estimator h he),half_estimator⟩⟩
  · rintro ⟨p,hp,h⟩
    exact no_probe tests entropy ⟨1,p,one_pos,hp,fun z P hz r hr =>
      ⟨(h z P hz r hr).mpr,(h z P hz r hr).mp⟩⟩
  · rintro b hb hb' ⟨p,hp,h⟩
    have hl : (b:ℝ) < 1 := by exact_mod_cast hb'
    exact no_probe tests entropy ⟨b,p,by positivity,hp,fun z P hz r hr =>
      ⟨fun t => (h z P hz r hr).mpr t.le,fun t => lt_of_le_of_lt ((h z P hz r hr).mp t) hl⟩⟩

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances

theorem solution : ∀ (tests : HardTests) (entropy : EntropyConstruction),
    (¬ RecognizesBase (fun b => b < 1)) ∧
    (∀ b : ℚ, 0 < b → b < 1 → ¬ RecognizesBase (fun x => x ≤ (b : ℝ))) ∧
    (∀ ε : ℝ, EstimatesBase ε ↔ 1 / 2 ≤ ε) :=
  @Noncomputability.Advances.certificates_from_constructions
