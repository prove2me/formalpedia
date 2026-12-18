-- Prove2me | Theorems.hex_2b.hex_f1.Thm_GlobalTheory_ConeSoB_finite_range_of_lattice
-- name    : GlobalTheory.ConeSoB.finite_range_of_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:55.549481+00:00
-- url     : https://prove2.me/theorems/2bf1b8c3-892f-5a37-94ff-2cff3373f8f3
-- title:
--   Cone So B: finite range of lattice
-- statement:
--   The Cone So B construction uses the finite range of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEvaluationThetaEquivariant.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEvaluationThetaEquivariant.lean#L14-L31

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantMaxCompactActionStatement
import Definitions.hex_34.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzBruhatLatticeStatement
import Definitions.hex_7c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenTripleRelationStatement
import Definitions.hex_b4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompactStatement
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationThetaEquivariant
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConeSoB

theorem GlobalTheory.ConeSoB.finite_range_of_lattice {α β G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [Zero β]
    (f : α → β) (p : α → G) (Λ : AddSubgroup G) (hΛ : IsOpen (Λ : Set G)) (C : Set G) (hC : IsCompact C)
    (hinv : ∀ a a', p a' - p a ∈ Λ → f a' = f a) (h0 : ∀ a, p a ∉ C → f a = 0) : (Set.range f).Finite := by sorry
