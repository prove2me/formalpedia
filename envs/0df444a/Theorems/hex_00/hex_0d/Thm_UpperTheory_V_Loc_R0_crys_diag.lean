-- Prove2me | Theorems.hex_00.hex_0d.Thm_UpperTheory_V_Loc_R0_crys_diag
-- name    : UpperTheory.V.Loc.R0.crys_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:40:34.400508+00:00
-- url     : https://prove2.me/theorems/000d68a6-0126-53b8-96cc-7909f327396d
-- title:
--   R0: crys diag
-- statement:
--   The R0 construction uses the crys diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L189-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L189-L212

import Definitions.hex_e6.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemGKBot
import Definitions.hex_a1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFilDDiag
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {l : ℕ} [Fact l.Prime]
variable {A : Type} [CommRing A] [Algebra ℚ_[l] A] {n : ℕ} {K : FinExt l}
  {ρ : ↥(GK K) →* GL (Fin n) A} {κ : Fin n → ↥(GK K) →* Aˣ}
  (hρ : ∀ g, (ρ g : Matrix (Fin n) (Fin n) A) = Matrix.diagonal fun a => (κ a g : A))
include hρ

theorem UpperTheory.V.Loc.R0.crys_diag {L : FinExt l} (h : K.1 ≤ L.1) (hN : ((GK L).subgroupOf (GK K)).Normal)
    (hC : Crys L ((colRep ρ).comp (incl h))) (t : Fin n → ↥(GK K) → A) (x : Fin n → A ⊗[ℚ_[l]] Bcr l)
    (hx : ∀ a, x a ∈ Dcr (GK L).subtype (chRep ((κ a).comp (incl h))))
    (hB : ∀ a, ∀ y ∈ Dcr (GK L).subtype (chRep ((κ a).comp (incl h))),
      ∃! c : A ⊗[ℚ_[l]] ↥(K0 L), y = smulC A L c (x a))
    (ht : ∀ a γ, actC (GK K).subtype (chRep (κ a)) γ (x a) = t a γ • x a) :
    CrysTypeOver K L h (colRep ρ) n fun γ => ∑ a, t a γ := by sorry
