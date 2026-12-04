-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvFil_finrank_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:40.965829+00:00
-- url     : https://prove2.me/submissions/90e888da-80d0-4650-bc28-97a7158dcd6f

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
import Theorems.hex_9a.hex_87.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__VB_injective_4333b14a71d1
import Theorems.hex_15.hex_f7.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___letter_1d51772a36e6
import Theorems.hex_78.hex_2b.Thm_Formalism_MainNotions_N_Ln03_Pf_lvFil_letter_fin
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (hfin : FiniteDimensional LL ↥(Dcris PD T.ρ)) (i : ZMod n) :
    Module.finrank LL ↥(DcrisL PD T.ρ (W.emb i)) ≤ Module.finrank LL ↥(DcrisL PD T.ρ (W.emb (i + 1))) := by
  have := lvFil_letter_fin (W := W) hfin (i + 1)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (φVB PD (LL := LL) (V := T.V)).restrict (fun x hx => lvFil_φ_letter (W := W) (T := T) i hx)) ?_
  intro x y hxy
  exact Subtype.ext (lvFil_φVB_injective PD (congrArg Subtype.val hxy))
end Formalism.MainNotions.N.Ln03.Pf
