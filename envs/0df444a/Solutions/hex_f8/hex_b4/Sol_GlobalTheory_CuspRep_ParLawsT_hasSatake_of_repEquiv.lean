-- Prove2me | solution 1 for GlobalTheory.CuspRep.ParLawsT.hasSatake_of_repEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:38:08.877482+00:00
-- url     : https://prove2.me/submissions/339d5624-90f8-47d1-9a06-049478477c5c

import Mathlib
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalIffUnrOfLawsT
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTExistsIff
import Definitions.hex_05.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
import Theorems.hex_4a.hex_68.Thm_CompanionTheory_RgGu_SRC_StageC_Emb_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_LocLanglands_fixed_ne_bot_of_equiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_Whittaker_IsGeneric_of_surjective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.CuspRep.ParLaws
namespace GlobalTheory.CuspRep.ParLawsT
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GL (Fin n) k) V} {π' : Representation ℂ (GL (Fin n) k) W} (φ : π.Equiv π')
    (hirr : π'.IsIrreducible) {α : Fin n → ℂˣ} (h : HasSatake π α) : HasSatake π' α :=
  ⟨hirr, fixed_ne_bot_of_equiv φ h.2.1,
    (IsSubquotient.of_surjective φ.toIntertwiningMap φ.toLinearEquiv.surjective).trans h.2.2⟩
end GlobalTheory.CuspRep.ParLawsT
