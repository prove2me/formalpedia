-- Prove2me | Theorems.hex_3c.hex_8c.Thm_Formalism_IndefR_Fock_IoExist_block_diagonal_of_blocks_eq
-- name    : Formalism.IndefR.Fock.IoExist.block_diagonal_of_blocks_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:21:42.944358+00:00
-- url     : https://prove2.me/theorems/3c8ca995-1213-5a14-aee4-03c79ac78d7e
-- title:
--   Io Exist: block diagonal of blocks eq
-- statement:
--   The Io Exist construction uses the block diagonal of blocks eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L209-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L209-L223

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
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.IoExist.block_diagonal_of_blocks_eq (p : D.what₂.Tau → ℕ) (kk : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ)
    (hk : ∀ τ, kk τ * sgnDiag p τ = sgnDiag p τ * kk τ) (τ : D.what₂.Tau) :
    blockDiagonalOfBlocks p (blk1 p kk) (blk2 p kk) τ = kk τ := by sorry
