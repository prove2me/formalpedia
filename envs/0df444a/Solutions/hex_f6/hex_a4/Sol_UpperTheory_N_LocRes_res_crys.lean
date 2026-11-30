-- Prove2me | solution 1 for UpperTheory.N.LocRes.res_crys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:21.244914+00:00
-- url     : https://prove2.me/submissions/82b3f905-1683-4124-9928-5038b3a337b5

import Mathlib
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Theorems.hex_99.hex_50.Thm_Formalism_MainNotions_N_isJumpV_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.LocRes
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.LocRes
theorem _root_.solution (LT : LocTheory) (hres : ElementDenominator.CrystallineRestrictionToExtension LT)
    (hF : ∀ K LL : FinExt l, TruncatedSeriesCountingIdentities.FontaineAt ((LT l).PD K) ↥LL.1 ↥(OL LL))
    {K K' LL : FinExt l} (hKK : K.1 ≤ K'.1) (hle : GK K' ≤ GK K) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
    (hT : IsCrys ((LT l).PD K) T.ρ) :
    IsCrys ((LT l).PD K') (res hle T).ρ ∧ ∀ (τ : ↥K'.1 →ₐ[ℚ_[l]] ↥LL.1) (a : ℤ),
      IsJumpV ((LT l).PD K') (res hle T).ρ τ a ↔
        IsJumpV ((LT l).PD K) T.ρ (τ.comp (IntermediateField.inclusion hKK)) a := by
  obtain ⟨h1, h2⟩ := hres l K' K hKK hle LL T hT
  refine ⟨h1, fun τ a => ?_⟩
  rw [isJumpV_iff _ _ ((hF K' LL).2.2.2 (GRep.ofLat (res hle T)) h1),
    isJumpV_iff _ _ ((hF K LL).2.2.2 (GRep.ofLat T) hT), h2]
end UpperTheory.N.LocRes
