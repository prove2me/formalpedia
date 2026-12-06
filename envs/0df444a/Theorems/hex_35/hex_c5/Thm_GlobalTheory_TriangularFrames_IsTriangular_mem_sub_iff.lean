-- Prove2me | Theorems.hex_35.hex_c5.Thm_GlobalTheory_TriangularFrames_IsTriangular_mem_sub_iff
-- name    : GlobalTheory.TriangularFrames.IsTriangular.mem_sub_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:13:04.272438+00:00
-- url     : https://prove2.me/theorems/35c5f857-8028-5ee1-893c-225d170c476c
-- title:
--   Is Triangular: mem sub iff
-- statement:
--   The Is Triangular construction uses the mem sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L103-L111

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}

theorem GlobalTheory.TriangularFrames.IsTriangular.mem_sub_iff (H : IsTriangular v rk e g) (hv : ∀ j, IsFrame (v j))
    {S : Finset α} (hS : ∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S) (j : J) {V : C.Opens}
    (h : V ≤ T j) {x : Γ(F, V)} : x ∈ (sub hv e S).sec V ↔ x ∈ spn v e S j h := by sorry
