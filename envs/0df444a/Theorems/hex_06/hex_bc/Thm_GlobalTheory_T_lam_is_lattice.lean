-- Prove2me | Theorems.hex_06.hex_bc.Thm_GlobalTheory_T_lam_is_lattice
-- name    : GlobalTheory.T.lam_is_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:22:46.343381+00:00
-- url     : https://prove2.me/theorems/06bc7d80-d6dd-549f-a9f1-2fb7ac2086f3
-- title:
--   T: lam is lattice
-- statement:
--   The T construction uses the lam is lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LamIsLatticeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LamIsLatticeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_66.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LamIsLattice
import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_87.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LamIsLatticeStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lam_is_lattice : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (c : Matrix (Fin m) (Fin m) K), IsLat (lam c) := by sorry
