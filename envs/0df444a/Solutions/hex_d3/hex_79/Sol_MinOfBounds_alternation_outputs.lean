-- Prove2me | solution 1 for MinOfBounds.alternation_outputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:25:45.241603+00:00
-- url     : https://prove2.me/submissions/ca137c5f-930c-450a-965d-d3abf2e9591f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d9.hex_56.Def_MinOfBounds_Defs
import Definitions.hex_8e.hex_c9.Def_MinOfBounds_Rename
import Definitions.hex_cd.hex_be.Def_MinOfBounds_Arith
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_ef.hex_4a.Def_VariableBound_Paper_MainTheorem
import Definitions.hex_74.hex_2c.Def_VariableBound_Paper_Rename_Compact
import Definitions.hex_48.hex_25.Def_VariableBound_Paper_Rename_End
import Definitions.hex_f6.hex_cd.Def_MinOfBounds_Main
import Theorems.hex_88.hex_13.Thm_MinOfBounds_bothComputeTheSameNumber
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_46.hex_4d.Thm_MinOfBounds_overheadGoesIntoC
import Theorems.hex_b3.hex_8f.Thm_MinOfBounds_renamedCodeIsPolynomial
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
import Theorems.hex_e1.hex_a9.Thm_VariableBound_Rename_lengthEncC
import Theorems.hex_ad.hex_1c.Thm_Wrap_Outputs_mono
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open MinOfBounds
open Turing Groundwork Wrap TwoMachines MainTheoremForms
open Sat3 (CNF)
namespace MinOfBounds
theorem _root_.solution {pre : List Bool → List Bool} (hpre : RenamesTheVariablesThatOccur pre) {M₁ : TM2ComputableAux Bool Bool} {C₁ : ℕ} (h₁ : MeetsBoundInM M₁ C₁)
    {M₂ : TM2ComputableAux Bool Bool} {C₂ : ℕ} (h₂ : ThmVariablesBFor M₂ C₂) {post : List Bool → List Bool} {N : TM2ComputableAux Bool Bool} {q : ℕ} (hN : Alternates M₁ M₂ pre pre post post N q) :
    ∃ C : ℕ, ∀ (k V : ℕ) (φ : CNF V), 1 ≤ k → SatK.IsKCNF k φ → 2 ≤ φ.length → 4 ≤ numOcc φ →
      Outputs N (encC k φ) (post (SatK.binary (numOcc φ) (numSatOcc φ))) (timeCor C k φ.length (numOcc φ) + C * (encC k φ).length ^ C) := by
  obtain ⟨a, ha⟩ := renamedCodeIsPolynomial
  obtain ⟨C, hC⟩ := overheadGoesIntoC C₁ C₂ q a
  refine ⟨C, fun k V φ hk hφ hm hn => ?_⟩
  obtain ⟨b₁, b₂⟩ := bothComputeTheSameNumber M₁ C₁ h₁ M₂ C₂ h₂ k V φ hk hφ hm hn
  rw [← hpre k V φ hk hφ] at b₁ b₂
  have hL : 1 ≤ (encC k φ).length := by
    rw [VariableBound.Rename.lengthEncC]
    omega
  refine Outputs.mono (hN (encC k φ) _ _ _ _ b₁ b₂ rfl) ?_
  rw [hpre k V φ hk hφ]
  exact hC k φ.length (numOcc φ) (encC k φ).length (renamedCode k φ).length hk hm hn hL (ha k V φ hk hφ)
end MinOfBounds
