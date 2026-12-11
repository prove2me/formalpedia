-- Prove2me | Theorems.hex_1d.hex_bd.Thm_GlobalTheory_Mem_NonzeroPlacesOverPrimes_dual_fg
-- name    : GlobalTheory.Mem.NonzeroPlacesOverPrimes.dual_fg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:35:49.475999+00:00
-- url     : https://prove2.me/theorems/1dbd238c-5db0-5cdc-8433-7b62f2411109
-- title:
--   Nonzero Places Over Primes: dual fg
-- statement:
--   The Nonzero Places Over Primes construction uses the dual fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/W1idxUnionW1jwFinite.lean#L23-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/W1idxUnionW1jwFinite.lean#L23-L70

import Mathlib
import Definitions.hex_00.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ForcedContentSupportPrimes
import Definitions.hex_26.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdxVanishOffFinite
import Definitions.hex_24.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_W1idxUnionW1jwFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NonzeroPlacesOverPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain

theorem GlobalTheory.Mem.NonzeroPlacesOverPrimes.dual_fg {K : Type} [Field K] [NumberField K] [StarRing K] {d : ℕ} (H : Matrix (Fin d) (Fin d) K)
    (hH : IsUnit H.det) (A : Submodule (𝓞 K) (Fin d → K)) (hA : Submodule.IsLattice K A) :
    (Formalism.HermitianLatticesTheory.dual (Formalism.DivisionValues.hform H) A).FG := by sorry
