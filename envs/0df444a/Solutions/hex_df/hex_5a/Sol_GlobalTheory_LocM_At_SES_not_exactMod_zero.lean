-- Prove2me | solution 1 for GlobalTheory.LocM.At.SES.not_exactMod_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:03.59669+00:00
-- url     : https://prove2.me/submissions/4d42bd3a-f01f-425b-86e2-f7164f09e539

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomAppHomOfRestrictImage
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsFiniteQCHomModOfExact
import Theorems.hex_2a.hex_71.Thm_GlobalTheory_PtNorm_not_isZero_cokernel_pow
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_LocM_At_SES_isZero_of_exactMod_zero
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.VB GlobalTheory.PtNorm
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.At
variable (ct : At S κ p) {Z : ct.Mdl}
variable {ct}
namespace GlobalTheory.LocM.At
namespace SES
theorem _root_.solution {F₁ F₂ F₃ : ct.Sh Z} (h : ct.IsInv F₂) (y : ct.Pt Z) {k : ℕ} (hk : k ≠ 0) :
    ¬ (⟨F₁, F₂, F₃, k, 0, 0⟩ : ct.SES Z).ExactMod k := fun h' =>
  not_isZero_cokernel_pow y.z ct.hp.one_lt h hk (SES.isZero_of_exactMod_zero h')
end SES
end GlobalTheory.LocM.At
