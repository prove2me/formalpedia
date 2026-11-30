-- Prove2me | Theorems.hex_13.hex_e4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiscriminantKernelAutomorphisms_mem_orthModIsotropicLatticePerpNegative_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms.mem_orthModIsotropicLatticePerpNegative_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:06:07.55162+00:00
-- url     : https://prove2.me/theorems/13e40e69-ee26-53d0-b606-c26c5075a131
-- title:
--   Discriminant Kernel Automorphisms: mem orth Mod Isotropic Lattice Perp Negative iff
-- statement:
--   The Discriminant Kernel Automorphisms construction uses the mem orth Mod Isotropic Lattice Perp Negative iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/DiscriminantKernelAutomorphisms.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/DiscriminantKernelAutomorphisms.lean#L115-L124

import Mathlib
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_e2.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DiscriminantKernelAutomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms.mem_orthModIsotropicLatticePerpNegative_iff (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (hz : F0.z = D.zmOf u) (Λ : LatV D) (w : (D.sp.X 0).V) :
    w ∈ flagPairDefinitePartLattice D F0 Λ ↔ (w, (0 : D.host.E)) ∈ latL D F0 Λ := by sorry
