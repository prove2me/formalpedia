-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.odd_b
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:52:22.010189+00:00
-- url     : https://prove2.me/submissions/801e315c-9822-496a-9444-0c5e8f8970c7

import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Mathlib.Tactic
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution {a : ℕ} {b c : ℤ} {d : ℕ} (hOK : CmOK a b c d) : Odd b  := by
  obtain ⟨h1, ha, h8, hp⟩ := hOK
  rcases Int.even_or_odd b with ⟨k, hk⟩ | hodd
  · exfalso
    have h2 : (d : ℤ) = 4 * ((a : ℤ) * c - k * k) := by rw [hk] at h1; nlinarith
    omega
  · exact hodd

