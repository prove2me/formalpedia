-- Prove2me | Theorems.hex_2a.hex_8d.Thm_GlobalTheory_MtInType_bwd_ad
-- name    : GlobalTheory.MtInType.bwd_ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:57.089078+00:00
-- url     : https://prove2.me/theorems/2a8df24e-cdf3-5e1f-9c6f-71606da8a768
-- title:
--   Mt In Type: bwd ad
-- statement:
--   The Mt In Type construction uses the bwd ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteLevelFormsIffStdGroupTypeSpace.lean#L173-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteLevelFormsIffStdGroupTypeSpace.lean#L173-L212

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInType
variable {D : D7}
variable {V : HSp D} {hr : D.R.r ≤ V.rank} {Pg Q : Finset (Pl D.host.E)} {chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
  {c : CoefA V} {P : principalLevelFrame.RowPsi V V.rank} {e : ReciprocityTheory.Aut.GQ D.host.E V.rank ≃* Formalism.L2.Theta.GQ V}
  {G₀ : Type} [Group G₀] {eG : G₀ ≃* G0 Pg D.R.r} {P₀ : Subgroup G₀} {ψ₀ : P₀ →* D.what₂.LLˣ}
local notation "LE" => levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)
local notation "LP" => datV D V.rank hr Pg Q (levPOf eG D.what₂.embLL P₀ ψ₀) chi xi
set_option maxHeartbeats 4000000

theorem GlobalTheory.MtInType.bwd_ad (hg : V.gram = 1) (hU : UnitFr P) (hR : RatIso P e)
    (red : (LE).Q →* G₀)
    (hred : ∀ q : (LE).Q, eG (red q) =
      rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (Formalism.UG.bc (swapAE D) ((q : Bridge.Gf V) : GL _ _)))
    {F : Bridge.Gf V → c.W}
    (hAut : ∀ (γ : ReciprocityTheory.Aut.GQ D.host.E V.rank) (g : Formalism.AUTREP.GAf D.host.E V.rank),
      F (toGf P (↑γ * g)) = c.coef.ρ (e γ) (F (toGf P g)))
    (law : ∀ κ (hJ : κ ∈ stdJ (LP)) (g : Formalism.AUTREP.GAf D.host.E V.rank),
        F (toGf P (g * κ)) = ((stdX (LP) ⟨κ, hJ⟩ : ℂˣ) : ℂ) • F (toGf P g)) :
    F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (LE).J (LE).χ := by sorry
