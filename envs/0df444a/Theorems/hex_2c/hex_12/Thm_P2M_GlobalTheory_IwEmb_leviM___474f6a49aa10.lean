-- Prove2me | Theorems.hex_2c.hex_12.Thm_P2M_GlobalTheory_IwEmb_leviM___474f6a49aa10
-- name    : P2M_GlobalTheory_IwEmb_leviM___474f6a49aa10
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:58.828874+00:00
-- url     : https://prove2.me/theorems/2c12546d-4d5b-5d57-b6eb-aef4e65b8db1
-- title:
--   P2 M Global Theory Iw Emb levi M   474f6a49aa10: P2 M Global Theory Iw Emb levi M   474f6a49aa10
-- statement:
--   The P2 M Global Theory Iw Emb levi M   474f6a49aa10 construction uses the P2 M Global Theory Iw Emb levi M   474f6a49aa10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L107-L109

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem
variable {A : Type} [CommRing A] {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A}
  {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}

theorem P2M_GlobalTheory_IwEmb_leviM___474f6a49aa10 (hQP : Q * frame x y ι = 1) (G : Matrix (Fin b) (Fin b) A) (t s : A) (z : Fin b → A) :
    leviM x y ι Q G t s *ᵥ (ι *ᵥ z) = ι *ᵥ (G *ᵥ z) := by sorry

alias «GlobalTheory».«IwEmb».«leviM_ι» := P2M_GlobalTheory_IwEmb_leviM___474f6a49aa10
