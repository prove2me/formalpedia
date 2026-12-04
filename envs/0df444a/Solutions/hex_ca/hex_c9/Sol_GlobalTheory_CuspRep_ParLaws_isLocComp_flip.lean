-- Prove2me | solution 1 for GlobalTheory.CuspRep.ParLaws.isLocComp_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:07:46.534257+00:00
-- url     : https://prove2.me/submissions/efb52edb-79bb-473b-940c-3a5336d7bd3d

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_19.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FixedNeBotOfEquiv_e36500a4a0ecb708
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsBorelSphRevInv
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Theorems.hex_21.hex_74.Thm_GlobalTheory_CuspRep_ParLaws_thetaGL_locGL
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp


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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip
open GlobalTheory.Mem.Chr hiding HChar
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLaws
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
namespace GlobalTheory.CuspRep.ParLaws
theorem _root_.solution {π : CuspSub L a} (hπ : π.IsCsd) {w : HeightOneSpectrum (𝓞 L)}
    {σ : SmIrr (GL (Fin a) (w.adicCompletion L))} (hσ : π.IsLocComp w σ) :
    π.IsLocComp (conjSrc (IsCMField.complexConj L).toRingEquiv w)
      ⟨σ.V, σ.ρ.comp (flip (conjLoc (IsCMField.complexConj L).toRingEquiv w) a),
        isSmooth_comp σ.smooth _ (continuous_flip (conjLoc_spec _ w).1),
        isIrreducible_comp σ.irred _ (flip_surjective (conjLoc_surjective _ w))⟩ := by
  obtain ⟨T, hT⟩ := hπ
  obtain ⟨f, h0, hf⟩ := hσ
  refine ⟨T.toLinearMap ∘ₗ f ∘ₗ σ.ρ (PhiU a _ * longElt a _), fun h => h0 (LinearMap.ext fun v => T.injective ?_),
    fun g v => ?_⟩
  · have := LinearMap.congr_fun h (σ.ρ (PhiU a _ * longElt a _)⁻¹ v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
    rw [LinearMap.zero_apply, map_zero]
    exact this
  · change T (f (σ.ρ _ (σ.ρ (flip _ a g) v))) = π.op (.fin _) (T (f (σ.ρ _ v)))
    rw [← hT, thetaOp, thetaGL_locGL, ← CuspSub.locRep_eq, ← hf, ← Module.End.mul_apply, ← map_mul,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
end GlobalTheory.CuspRep.ParLaws
