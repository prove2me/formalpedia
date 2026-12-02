-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__Dpow_letter_2d036c224ee2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:17:33.521054+00:00
-- url     : https://prove2.me/submissions/9de5fb5c-d527-4eec-aae4-d984bcc986e4

import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
variable (W : LocWach PD LL O v n) (A : ArcP n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c : ZMod n) {d : ℕ} (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (k₀ : Fin d)
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesD
variable (W : LocWach PD LL O v n)
theorem _root_.solution {T : LocLat G Qp LL O} {i : ZMod n} {x : W.DD T}
    (hx : (letE (O := O) i : LetA O n) • x = x) (e : ℕ) :
    (letE (O := O) (i + (e : ZMod n)) : LetA O n) • ((W.φD T) ^ e) x = ((W.φD T) ^ e) x  := by
  induction e generalizing i x with
  | zero => simpa using hx
  | succ e ih =>
    have h1 := ih hx
    have hl : letφ (n := n) W.φ₀ (letE (O := O) (i + (e : ZMod n))) = letE (i + (e : ZMod n) + 1) := by
      funext j
      simp [letφ, letE, Pi.single_apply, sub_eq_iff_eq_add]
    have h3 : (algebraMap (LetA O n) W.EE (letE (O := O) (i + (e : ZMod n) + 1))) • (W.φD T) (((W.φD T) ^ e) x) = (W.φD T) (((W.φD T) ^ e) x) := by
      rw [← hl, ← W.φE_ext, ← W.φD_smul, algebraMap_smul, h1]
    rw [algebraMap_smul] at h3
    have h4 : ((W.φD T) ^ (e + 1)) x = (W.φD T) (((W.φD T) ^ e) x) := by
      rw [pow_succ']; rfl
    rw [h4]
    have h5 : (i + ((e + 1 : ℕ) : ZMod n)) = i + (e : ZMod n) + 1 := by push_cast; ring
    rw [h5]
    exact h3



