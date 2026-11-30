-- Prove2me | solution 1 for GlobalTheory.NL.Isog.sat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:37.396196+00:00
-- url     : https://prove2.me/submissions/f2401179-3575-47bd-8fd6-52a50f8cef85

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_90.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIntegralBis
import Definitions.hex_73.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SaturatedAndIsogenyInvariant
import Theorems.hex_36.hex_53.Thm_GlobalTheory_NL_Isog_pow_smul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Isog
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace GlobalTheory.NL.Isog
theorem _root_.solution (T : LocLat G Qp LL O)
    (hs : ∀ (m : ℕ) (x : W.DD T), ((PD.p : O) ^ m) • x ∈ W.N T → x ∈ W.N T) : wachSaturated W T := by
  rintro x ⟨k, hk⟩
  rw [pow_smul_eq] at hk
  exact hs k x hk
end GlobalTheory.NL.Isog
