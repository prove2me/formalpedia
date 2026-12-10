-- Prove2me | solution 1 for GlobalTheory.AnnCompactStdChar.isCompact_annihilator_of_isStdChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:48:44.089416+00:00
-- url     : https://prove2.me/submissions/951bbc11-3f90-40a3-b87e-45facf7b82f1

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStanding
import Definitions.hex_a0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactFiniteAdeleAnnihilatorStdChar
import Theorems.hex_96.hex_e3.Thm_GlobalTheory_AnnCompactStd_isCompact_annihilator
import Theorems.hex_ff.hex_3e.Thm_GlobalTheory_BaseGoodPlace_isStd_of_isStdChar
import Theorems.hex_cd.hex_0e.Thm_GlobalTheory_SWQ_FinAnnih_isCompact_annihilator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.AnnCompactStdChar
namespace GlobalTheory.AnnCompactStdChar
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
    ∀ (κ : Type) [Fintype κ] (L : AddSubgroup (κ → FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
      IsOpen (L : Set (κ → FiniteAdeleRing (𝓞 D.host.F) D.host.F)) →
      IsCompact {x : κ → FiniteAdeleRing (𝓞 D.host.F) D.host.F | ∀ y ∈ L, ψ (pairA D.host.F 0 (x ⬝ᵥ y)) = 1} := by
  intro D ψ hψ κ _ L hL
  exact GlobalTheory.AnnCompactStd.isCompact_annihilator D.host.F ψ (GlobalTheory.BaseGoodPlace.isStd_of_isStdChar hψ) κ L hL
end GlobalTheory.AnnCompactStdChar
