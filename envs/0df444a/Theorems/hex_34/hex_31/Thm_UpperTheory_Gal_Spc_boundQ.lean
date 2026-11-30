-- Prove2me | Theorems.hex_34.hex_31.Thm_UpperTheory_Gal_Spc_boundQ
-- name    : UpperTheory.Gal.Spc.boundQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:38.718848+00:00
-- url     : https://prove2.me/theorems/3431aeaa-c20b-56d8-a330-ff7436b10fc8
-- title:
--   Spc: bound Q
-- statement:
--   The Spc construction uses the bound Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/BoundQ.lean#L24-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/BoundQ.lean#L24-L61

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_97.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_BoundQ
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical

theorem UpperTheory.Gal.Spc.boundQ :
    ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) P.β x t) (L : G.Level) (g : G.GAf) (q : ℕ) [Fact q.Prime], q ≠ p → ∃ B : ℝ, ∀ w : P.cent, P.toAf x t hx w ∈ L.K.toSubgroup.map (MulAut.conj g).toMonoidHom → ∀ i, ‖(((Module.finBasis ℚ G.C).repr ((w : G.Cˣ × ℚˣ).1 : G.C) i : ℚ) : ℚ_[q])‖ ≤ B := by sorry
