-- Prove2me | Theorems.hex_1a.hex_31.Thm_GlobalTheory_Proof_lattice_normal_form_coordinates_mem_unipotentRadical_of_isSemidirect
-- name    : GlobalTheory.Proof.lattice_normal_form_coordinates.mem_unipotentRadical_of_isSemidirect
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:11.230332+00:00
-- url     : https://prove2.me/theorems/1a3180e6-9b12-5ff9-8d19-7dd1c5081040
-- title:
--   lattice normal form coordinates: mem unipotent Radical of is Semidirect
-- statement:
--   The lattice normal form coordinates construction uses the mem unipotent Radical of is Semidirect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormCoordinates.lean#L127-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormCoordinates.lean#L127-L143

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.lattice_normal_form_coordinates
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect
variable {F : Type} [Field F] {n c : ℕ}

theorem GlobalTheory.Proof.lattice_normal_form_coordinates.mem_unipotentRadical_of_isSemidirect {r : (Fin (n + c) → F) ≃ₗ[F] (Fin (n + c) → F)}
    (hr : IsSemidirect (LinearMap.range (Loc.inX F n c)) (fun i : Fin c => Loc.eN F (n + c) (n + i.1)) r) :
    r ∈ Loc.R1 F n c := by sorry
