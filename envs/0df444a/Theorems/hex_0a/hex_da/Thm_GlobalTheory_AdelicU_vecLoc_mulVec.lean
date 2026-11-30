-- Prove2me | Theorems.hex_0a.hex_da.Thm_GlobalTheory_AdelicU_vecLoc_mulVec
-- name    : GlobalTheory.AdelicU.vecLoc_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:23:10.900105+00:00
-- url     : https://prove2.me/theorems/0adacd2c-0652-56da-bef3-a3da28f68935
-- title:
--   Adelic U: vec Loc mul Vec
-- statement:
--   The Adelic U construction uses the vec Loc mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L331-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L331-L335

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.AdelicU.vecLoc_mulVec (v : HeightOneSpectrum (𝓞 F)) (g : GAd σ J) (y : Fin n → Af F ⊗[F] E) :
    vecLoc v ((Formalism.MainNotions.StandardLattice.finMat σ J g).mulVec y) = (matHom _ σ J (proj σ J v g)).1 *ᵥ vecLoc v y := by sorry
