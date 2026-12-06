-- Prove2me | Theorems.hex_18.hex_ec.Thm_P2M_GlobalTheory_IwEmb_Q___6edf8631d81a
-- name    : P2M_GlobalTheory_IwEmb_Q___6edf8631d81a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:47:09.627596+00:00
-- url     : https://prove2.me/theorems/18ecb352-2dad-5975-abdd-10e1a0807c0d
-- title:
--   P2 M Global Theory Iw Emb Q   6edf8631d81a: P2 M Global Theory Iw Emb Q   6edf8631d81a
-- statement:
--   The P2 M Global Theory Iw Emb Q   6edf8631d81a construction uses the P2 M Global Theory Iw Emb Q   6edf8631d81a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L90-L91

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

theorem P2M_GlobalTheory_IwEmb_Q___6edf8631d81a (hQP : Q * frame x y ι = 1) (z : Fin b → A) : Q *ᵥ (ι *ᵥ z) = Sum.elim z 0 := by sorry

alias «GlobalTheory».«IwEmb».«Q_ι» := P2M_GlobalTheory_IwEmb_Q___6edf8631d81a
