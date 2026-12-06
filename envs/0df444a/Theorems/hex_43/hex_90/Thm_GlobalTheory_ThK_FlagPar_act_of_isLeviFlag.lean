-- Prove2me | Theorems.hex_43.hex_90.Thm_GlobalTheory_ThK_FlagPar_act_of_isLeviFlag
-- name    : GlobalTheory.ThK.FlagPar.act_of_isLeviFlag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:07:32.858493+00:00
-- url     : https://prove2.me/theorems/4390fac5-bad3-5c89-8fa9-e869097ab5d6
-- title:
--   Flag Par: act of is Levi Flag
-- statement:
--   The Flag Par construction uses the act of is Levi Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L169-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L169-L174

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagPar
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))} {i : ℕ}

theorem GlobalTheory.ThK.FlagPar.act_of_isLeviFlag {Y : Spc F E (d₁ - 2 * i)} {h₁ : UA σ Y.J} {m : UA σ W.J} (hm : IsLeviFlag H' pl i h₁ m) :
    mat m * incM F (flagX H' pl (i + 1)) = incM F (flagX H' pl (i + 1)) * (1 : GL (Fin (i + 1)) (AE F E)).1 ∧ ∀ z, ∃ a,
      mat m *ᵥ (incM F (chainEmb H' pl i) *ᵥ z) =
        incM F (chainEmb H' pl i) *ᵥ (h₁.1.1 *ᵥ z) + incM F (flagX H' pl (i + 1)) *ᵥ a := by sorry
