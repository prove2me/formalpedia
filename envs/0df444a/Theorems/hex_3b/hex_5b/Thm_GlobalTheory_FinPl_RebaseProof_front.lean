-- Prove2me | Theorems.hex_3b.hex_5b.Thm_GlobalTheory_FinPl_RebaseProof_front
-- name    : GlobalTheory.FinPl.RebaseProof.front
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:22:12.342748+00:00
-- url     : https://prove2.me/theorems/3b5bda52-05e1-508a-beff-81b686083004
-- title:
--   Rebase Proof: front
-- statement:
--   The Rebase Proof construction uses the front property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VacuumChangeAtSplitPlacesProof.lean#L150-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VacuumChangeAtSplitPlacesProof.lean#L150-L175

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_fa.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceChangeBaseVacuumHeisenbergCombinationStatement
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticePrescribedFinitelyManySplitPlacesStatement
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_e3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDataDistinctPlacesCommuteStatement
import Definitions.hex_69.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OverAllExists
import Definitions.hex_b2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewise
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactMapsPair
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumChangeAtSplitPlacesProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RebaseProof
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ι : Type} {p : ι → SplitPt D k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {α : ∀ i, Frame (p i) S n'} {β : ∀ i, Frame (p i) T n}
  {Ψ : ι → Matrix n n' k → ℂ}

theorem GlobalTheory.FinPl.RebaseProof.front (hstd : IsStdChar D ψ (-1)) (hunit : ∀ i, (p i).UnitAA) (hinj : Function.Injective fun i => (p i).v)
    {N₁S N'S : Lat S} {N₁T N'T : Lat T} (h1 : IsSelfDualC S N₁S) (h2 : IsSelfDualC T N₁T) (h3 : IsSelfDualC S N'S)
    (h4 : IsSelfDualC T N'T) (i : ι) (l : List ι) (hnd : l.Nodup) (hil : i ∉ l)
    {AS A'S : Submodule 𝒪[k] (n' → k)} {AT A'T : Submodule 𝒪[k] (n → k)} [AS.IsLattice k] [AT.IsLattice k]
    (hAS : (α i).IsLat N₁S AS) (hAT : (β i).IsLat N₁T AT) (hA'S : (α i).IsLat N'S A'S) (hA'T : (β i).IsLat N'T A'T)
    (hsame : ∀ j ∈ l, ∃ (ΛS : Submodule 𝒪[k] (n' → k)) (ΛT : Submodule 𝒪[k] (n → k)),
      (α j).IsLat N₁S ΛS ∧ (α j).IsLat N'S ΛS ∧ (β j).IsLat N₁T ΛT ∧ (β j).IsLat N'T ΛT)
    {g₁ g : WO S T → ℂ} (hg₁i : Vac ψ S T N₁S N₁T (· = (p i).v) g₁)
    (hg₁ : ∀ j ∈ l, Vac ψ S T N₁S N₁T (· = (p j).v) g₁) (hg : ∀ j ∈ l, Vac ψ S T N'S N'T (· = (p j).v) g)
    (hO : Over ψ (α i) (β i) N₁S N₁T g₁ (latInd A'S A'T) g) :
    ∀ f', OverAll ψ α β N₁S N₁T Ψ (i :: l) g₁ f' ↔ OverAll ψ α β N'S N'T Ψ (i :: l) g f' := by sorry
