-- Prove2me | solution 1 for QEC.Coding.PauliSymplectic.mem_scopedErrorFamily_sameSpaceErrorSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @dphz
-- created : 2026-11-05T17:53:05.203198+00:00
-- url     : https://prove2.me/submissions/fa64767a-5c81-48c5-99f0-c7efc4f9bda2

-- ID: fa600099-2581-4931-a27d-ff598d6a803e | NAME: QEC.Coding.PauliSymplectic.mem_scopedErrorFamily_sameSpaceErrorSet_iff | 未本地编译验证
import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]

theorem solution (B : Nat)
    (E : Semantics.Operator (Semantics.Qubit.QubitRegister ι)) :
    E ∈ (scopedErrorFamily (ι := ι) B).sameSpaceErrorSet ↔
      E ∈ scopedErrorOperators (ι := ι) B := by
  simp only [QEC.Semantics.FiniteKrausFamily.sameSpaceErrorSet, Set.mem_range,
    QEC.Coding.PauliSymplectic.scopedErrorOperators, Set.mem_image,
    QEC.Coding.PauliSymplectic.scopedErrorFamily]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.1, P.2, hP⟩
  · rintro ⟨P, hP, hPE⟩
    exact ⟨⟨P, hP⟩, hPE⟩
