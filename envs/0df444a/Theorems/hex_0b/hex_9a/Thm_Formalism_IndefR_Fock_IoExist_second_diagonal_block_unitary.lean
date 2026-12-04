-- Prove2me | Theorems.hex_0b.hex_9a.Thm_Formalism_IndefR_Fock_IoExist_second_diagonal_block_unitary
-- name    : Formalism.IndefR.Fock.IoExist.second_diagonal_block_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:32.002489+00:00
-- url     : https://prove2.me/theorems/0b9a73e1-2285-58e2-adf8-d4daadcff0ca
-- title:
--   Io Exist: second diagonal block unitary
-- statement:
--   The Io Exist construction uses the second diagonal block unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L261-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L261-L291

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m : ℕ}

theorem Formalism.IndefR.Fock.IoExist.second_diagonal_block_unitary (p : D.what₂.Tau → ℕ) (hp : ∀ τ, p τ ≤ m) (kk : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ)
    (hk : ∀ τ, kk τ * sgnDiag p τ = sgnDiag p τ * kk τ) (hu : ∀ τ, kk τ ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (τ : D.what₂.Tau) : blk2 p kk τ ∈ Matrix.unitaryGroup (Fin (m - p τ)) ℂ := by sorry
