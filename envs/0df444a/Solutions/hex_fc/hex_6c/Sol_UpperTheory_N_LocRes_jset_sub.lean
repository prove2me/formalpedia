-- Prove2me | solution 1 for UpperTheory.N.LocRes.jset_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:13:01.057702+00:00
-- url     : https://prove2.me/submissions/f9f55938-8a8a-46f2-877f-deb28946e8f1

import Mathlib
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Theorems.hex_f6.hex_a4.Thm_UpperTheory_N_LocRes_res_crys
import Theorems.hex_8c.hex_2b.Thm_Formalism_MainNotions_N_JsetEmb_jsetSplit_all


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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (hres : ElementDenominator.CrystallineRestrictionToExtension D.loc)
    (hF : ∀ K LL : FinExt l, TruncatedSeriesCountingIdentities.FontaineAt ((D.loc l).PD K) ↥LL.1 ↥(OL LL))
    {K K' LL : FinExt l} (hKK : K.1 ≤ K'.1) (hle : GK K' ≤ GK K) {s : ℕ} (h : Good K' s LL)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ) (U : Set ℤ)
    (hU : ∀ τ, JumpsInV ((D.loc l).PD K) T.ρ τ U) :
    LocalSituation.Jset (LocalSituation.sit D.loc HW l (D.locA l) K' s LL h) (res hle T) ⊆ U := by
  intro a ha
  obtain ⟨τ, hτ⟩ := JsetEmb.jsetSplit_all D HW l K' s LL h (res hle T) a ha
  exact hU _ a (((res_crys D.loc hres hF hKK hle T hT).2 τ a).1 hτ)
end UpperTheory.N.LocRes
