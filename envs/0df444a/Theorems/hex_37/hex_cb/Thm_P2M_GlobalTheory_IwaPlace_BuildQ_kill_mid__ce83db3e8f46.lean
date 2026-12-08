-- Prove2me | Theorems.hex_37.hex_cb.Thm_P2M_GlobalTheory_IwaPlace_BuildQ_kill_mid__ce83db3e8f46
-- name    : P2M_GlobalTheory_IwaPlace_BuildQ_kill_mid__ce83db3e8f46
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:14:41.985457+00:00
-- url     : https://prove2.me/theorems/37cb3c57-d39d-5619-b6c8-3c48a79d4328
-- title:
--   P2 M Global Theory Iwa Place Build Q kill mid  ce83db3e8f46: P2 M Global Theory Iwa Place Build Q kill mid  ce83db3e8f46
-- statement:
--   The P2 M Global Theory Iwa Place Build Q kill mid  ce83db3e8f46 construction uses the P2 M Global Theory Iwa Place Build Q kill mid  ce83db3e8f46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L119-L121

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_38.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitarySupportedAtPlaceOfDualIsotropicFram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.BuildQ
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)

theorem P2M_GlobalTheory_IwaPlace_BuildQ_kill_mid__ce83db3e8f46 {ε : AE D} (hεε : ε * ε = ε) {m n p q k : ℕ} {x : Mx D p q} (hx : ε • x = x)
    (A : Mx D m n) (B : Mx D n p) (X : Mx D q k) : (1 - ε) • (A ⬝ (B ⬝ (x ⬝ X))) = 0 := by sorry

alias «GlobalTheory».«IwaPlace».«BuildQ».«kill_mid₂» := P2M_GlobalTheory_IwaPlace_BuildQ_kill_mid__ce83db3e8f46
