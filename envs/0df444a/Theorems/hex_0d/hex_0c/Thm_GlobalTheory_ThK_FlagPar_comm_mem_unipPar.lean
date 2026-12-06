-- Prove2me | Theorems.hex_0d.hex_0c.Thm_GlobalTheory_ThK_FlagPar_comm_mem_unipPar
-- name    : GlobalTheory.ThK.FlagPar.comm_mem_unipPar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:06:50.157246+00:00
-- url     : https://prove2.me/theorems/0d0c0243-bc29-5d45-beda-4b1876f60c31
-- title:
--   Flag Par: comm mem unip Par
-- statement:
--   The Flag Par construction uses the comm mem unip Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L187-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L187-L193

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

theorem GlobalTheory.ThK.FlagPar.comm_mem_unipPar {Y : Spc F E (d₁ - 2 * i)} {h₁ : UA σ Y.J} {m u : UA σ W.J} (hm : IsLeviFlag H' pl i h₁ m)
    (hu : u ∈ unipFlag σ W H' pl i) : u * m * u⁻¹ * m⁻¹ ∈ unipPar σ W H' pl i := by sorry
