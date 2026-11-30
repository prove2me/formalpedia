-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.dual_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:27.455141+00:00
-- url     : https://prove2.me/submissions/12668e47-cfa4-4105-8736-cae546b0d4cd

import Mathlib
import Definitions.hex_45.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TmulEqSmulToV
import Definitions.hex_08.hex_73.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_GsmulZero
import Theorems.hex_77.hex_df.Thm_CrystallineSemistableComparison_AdicCoh_f_exists
import Theorems.hex_d2.hex_e0.Thm_CrystallineSemistableComparison_AdicCoh_extS_self
import Theorems.hex_db.hex_21.Thm_CrystallineSemistableComparison_AdicCoh_fin_of
import Theorems.hex_0c.hex_4a.Thm_CrystallineSemistableComparison_AdicCoh_hl_nondeg
import Theorems.hex_dc.hex_68.Thm_CrystallineSemistableComparison_AdicCoh_pull_cupL
import Theorems.hex_0b.hex_25.Thm_CrystallineSemistableComparison_AdicCoh_tmul_eq_smul_toV
import Theorems.hex_4a.hex_63.Thm_CrystallineSemistableComparison_AdicCoh_tmul_zero_of
import Theorems.hex_d4.hex_aa.Thm_CrystallineSemistableComparison_AdicCoh_tors_of_restr
import Theorems.hex_3c.hex_d9.Thm_CrystallineSemistableComparison_AdicGeo_comp_str
import Theorems.hex_61.hex_d1.Thm_CrystallineSemistableComparison_Adic_IsSys_map_smul
import Theorems.hex_a3.hex_92.Thm_CrystallineSemistableComparison_Adic_span_dual
import Theorems.hex_12.hex_42.Thm_CrystallineSemistableComparison_Adic_tmul_eq_zero
import Theorems.hex_65.hex_2d.Thm_CrystallineSemistableComparison_Adic_tmul_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (hI : ZIn) (M : Model l K) (hM : M.Good) (d : ℕ) (hc : M.Conn d) {r : ℕ} {Y : Fin r → Scheme.{0}}
    (j : ∀ s, Y s ⟶ GlobalTheory.Et.geom (PadicAlgCl l) M.q) (hj : IsSum j) (hint : ∀ s, IsIntegral (Y s))
    (i j' : ℕ) (hij : i + j' = 2 * d) (gen : ∀ s, Hl l (sch.obj (Y s)) ((i + j' : ℕ) : ℤ) 0)
    (hgen : ∀ s x, ∃ c : ℤ_[l], x = c • gen s) :
    Submodule.span ℚ_[l] {f : Module.Dual ℚ_[l] (M.V i) | ∃ (s : Fin r) (y : M.T j'),
      ∀ x : M.T i, ∃ z, M.CupT x y z ∧
        M.toV (i + j') z = f (M.toV i x) • M.toV (i + j') (extS l hI j hj _ 0 s (gen s))} = ⊤ := by
  have := fin_of hI M hM i
  refine Adic.span_dual _ fun v hv => ?_
  obtain ⟨c, x, rfl⟩ := Adic.tmul_surj v
  by_cases hc0 : c = 0
  · rw [hc0, zero_tmul]
  have hN : ((i + j' : ℕ) : ℤ) = 2 * (d : ℤ) := by exact_mod_cast hij
  obtain ⟨e, he⟩ := tors_of_restr l hI j hj (i : ℤ) 0 x fun s => by
    have := hint s
    obtain ⟨hp, hs⟩ := AdicGeo.comp_str hM hc j hj s
    refine hl_nondeg l hI (j s ≫ AdicGeo.str M) d (i : ℤ) (j' : ℤ) _ (hsum_ij i j') hN _ fun y' => ?_
    obtain ⟨f, hf⟩ := f_exists hI M j hj i j' gen hgen s y'
    have h0 := hv f ⟨s, _, hf⟩
    rw [tmul_eq_smul_toV M i c x, LinearMap.map_smul, smul_eq_mul, mul_eq_zero] at h0
    have h0' := h0.resolve_left hc0
    obtain ⟨z, hz, hzv⟩ := hf x
    rw [h0', zero_smul] at hzv
    obtain ⟨n, hn⟩ := (Adic.tmul_eq_zero (M := Hl l M.spc ((i + j' : ℕ) : ℤ) 0) z).1 hzv
    have hz' : z = cupL l hI (hsum_ij i j') (add_zero 0) x (extS l hI j hj j' 0 s y') := Subtype.ext (funext hz)
    refine ⟨n, ?_⟩
    rw [← extS_self l hI j hj j' 0 s y', ← pull_cupL, ← LinearMap.map_smul, ← hz', hn, map_zero]
  exact tmul_zero_of c x he
end CrystallineSemistableComparison.AdicCoh
