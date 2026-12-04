-- Prove2me | Theorems.hex_43.hex_ae.Thm_GlobalTheory_Mem_LiftTheta_map_eq_map_proj
-- name    : GlobalTheory.Mem.LiftTheta.map_eq_map_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:48:40.705346+00:00
-- url     : https://prove2.me/theorems/43aed7eb-29c9-56a4-8b8d-7360bc32eca8
-- title:
--   Lift Theta: map eq map proj
-- statement:
--   The Lift Theta construction uses the map eq map proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftMatrixComputesLiftRational.lean#L135-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftMatrixComputesLiftRational.lean#L135-L160

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {N H : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup H] [Module ℂ H]

theorem GlobalTheory.Mem.LiftTheta.map_eq_map_proj [StarRing K] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (th : M →ₗ[ℂ] N) {n d : ℕ} (J : (Fin n → K) →ₛₗ[σ] M) {Hm : Matrix (Fin n) (Fin n) K} {E : Matrix (Fin n) (Fin d) K}
    {Pr : Matrix (Fin d) (Fin n) K} (hp : IsOrthProj Hm E Pr) (hin : ∀ x y, inner ℂ (J x) (J y) = σ (hform Hm x y))
    (hle : Submodule.span ℂ (Set.range fun k => J (E *ᵥ Pi.single k 1)) ≤ (LinearMap.ker th)ᗮ)
    (hsur : ∀ y, th y ∈ Submodule.span ℂ (Set.range fun k => th (J (E *ᵥ Pi.single k 1)))) (x : Fin n → K) :
    th (J x) = th (J (E *ᵥ (Pr *ᵥ x))) := by sorry
