-- Prove2me | Theorems.hex_00.hex_9b.Thm_GlobalTheory_JetsOne_last_int
-- name    : GlobalTheory.JetsOne.last_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:17:57.830279+00:00
-- url     : https://prove2.me/theorems/009bfbf0-eb65-5c8d-807d-e84a3fa0a4a3
-- title:
--   Jets One: last int
-- statement:
--   The Jets One construction uses the last int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGlue.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGlue.lean#L59-L77

import Mathlib
import Definitions.hex_55.hex_03.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsChain
import Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.JetsOne
variable {D : D7}
variable {A A' : HSp D} {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  (ρ : GA D A →* Module.End ℂ M) (Λ : Module.Dual ℂ M) (ρ' : GA D A' →* Module.End ℂ M') (Λ' : Module.Dual ℂ M')
  (s : GA D A' →* GA D A) (e : GfC A' → GfC A) (B : M →ₗ[ℂ] M' →ₗ[ℂ] ℂ)
variable {ρ Λ ρ' Λ' s e B} (h : LastOK ρ Λ ρ' Λ' s e B) {F : GA D A → ℂ} {F' : GA D A' → ℂ} {v : GfC A → M} {v' : GfC A' → M'}
  (hF : IsFinReal ρ F Λ v) (hF' : IsFinReal ρ' F' Λ' v')
include h hF hF'

theorem GlobalTheory.JetsOne.last_int (hFa : ∀ γ ∈ GQ A, ∀ g, F (γ * g) = F g) (hFa' : ∀ γ ∈ GQ A', ∀ g, F' (γ * g) = F' g)
    {K K₀ : Subgroup (GL (Fin A'.rank) (Lev.EAf D))} (hK : IsOpenCompactLevel _ K) (hK₀ : IsOpenCompactLevel _ K₀) (hle : K ≤ K₀)
    {μ : Measure (GA D A')} {fd : Set (GA D A')} (hμ : IsMeasDef _ K₀ μ fd)
    (hr : ∀ k ∈ Lev.levA _ K, (∀ g, F (g * s k) = F g) ∧ ∀ g, F' (g * k) = F' g) :
    ∫ g in fd, F (s g) * F' g ∂μ = ∑ᶠ c : FinCl A' K, wgt A' μ K c * B (v (e (Quotient.out c))) (v' (Quotient.out c)) := by sorry
