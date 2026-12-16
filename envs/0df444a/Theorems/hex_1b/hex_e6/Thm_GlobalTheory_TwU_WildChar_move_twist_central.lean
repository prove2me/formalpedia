-- Prove2me | Theorems.hex_1b.hex_e6.Thm_GlobalTheory_TwU_WildChar_move_twist_central
-- name    : GlobalTheory.TwU.WildChar.move_twist_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:46.260146+00:00
-- url     : https://prove2.me/theorems/1be661ee-a3b8-5b75-bcef-e14832225ea0
-- title:
--   Wild Char: move twist central
-- statement:
--   The Wild Char construction uses the move twist central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L312-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L312-L329

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.WildChar
open _root_.Formalism.L2.Col _root_.Formalism.L2.DIV _root_.Formalism.L2.Ker _root_.Formalism.UG _root_.Formalism.L2.Forms
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}

theorem GlobalTheory.TwU.WildChar.move_twist_central (S : StepLevel F E σ J T f bad) (P : HeightOneSpectrum (𝓞 E)) (η : (P.adicCompletion E)ˣ →* ℂˣ)
    (k : basePts (twistLev S P η)) (s : (AfE F E)ˣ) (hm : Matrix.GeneralLinearGroup.scalar (Fin n) s ∈ (moveLev k).U) (e : (moveLev k).chi ⟨_, hm⟩ = 1) :
    ∃ hm' : Matrix.GeneralLinearGroup.scalar (Fin n) s ∈ S.U,
      S.chi ⟨_, hm'⟩ * η (Units.map (adAt F P).toMonoidHom (s ^ n)) = 1 := by sorry
