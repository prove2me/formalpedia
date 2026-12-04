-- Prove2me | Theorems.hex_2a.hex_31.Thm_GlobalTheory_AdjMove_entry_eq
-- name    : GlobalTheory.AdjMove.entry_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:12:41.425513+00:00
-- url     : https://prove2.me/theorems/2a3132c7-568e-5ff9-b748-074e5f1e50b5
-- title:
--   Adj Move: entry eq
-- statement:
--   The Adj Move construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedMUMatMove.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedMUMatMove.lean#L53-L61

import Mathlib
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfOnto
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DetSubMemOfConj
import Definitions.hex_6b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOneStatement
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjMove
variable {A R k : Type} [CommRing A] [CommRing R] [CommRing k] {m n : ℕ}

theorem GlobalTheory.AdjMove.entry_eq {E : Type} [CommRing E] (f : E →+* R) (φ : A →+* R) (c : R) (P : Matrix (Fin m) (Fin m) R)
    (Q : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin n) E) (G : Matrix (Fin n) (Fin n) E)
    (β : Matrix (Fin n) (Fin n) R) (Z : Fin m → Fin n → A) (h : ∀ b a, f (X b a) = φ (Z b a)) :
    (fun b a => c * (P * (Q * X * G).map f * β) b a) = adj φ (lft c P (Q.map f)) (G.map f * β) Z := by sorry
