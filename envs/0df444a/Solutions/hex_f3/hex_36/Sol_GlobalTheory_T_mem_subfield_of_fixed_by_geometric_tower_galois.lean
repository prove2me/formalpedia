-- Prove2me | solution 1 for GlobalTheory.T.mem_subfield_of_fixed_by_geometric_tower_galois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:31.675023+00:00
-- url     : https://prove2.me/submissions/aceaac26-9430-4327-a94f-5cf276127ae8

import Mathlib
import Definitions.hex_5d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSubfieldOfFixedByGeometricTowerGalois
import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_be.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSubfieldOfFixedByGeometricTowerGaloisStatement
import Theorems.hex_c5.hex_95.Thm_GlobalTheory_GeoFix_mem_of_fixed_ggeo_gn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (n : ℕ) (F : Subfield Ω), (∀ c : O0 p, algebraMap (O0 p) Ω c ∈ F) → (∀ x : Ω, IsAlgZp p x → x ∈ F) → T.qq n ∈ F → ∀ o : Ω, (∀ g ∈ Ggeo p Ω ⊓ Gn T n, g o = o) → o ∈ F := by
  first | exact @GlobalTheory.GeoFix.mem_of_fixed_ggeo_gn | exact GlobalTheory.GeoFix.mem_of_fixed_ggeo_gn | (intros; apply GlobalTheory.GeoFix.mem_of_fixed_ggeo_gn <;> assumption)
end _root_.GlobalTheory.T
