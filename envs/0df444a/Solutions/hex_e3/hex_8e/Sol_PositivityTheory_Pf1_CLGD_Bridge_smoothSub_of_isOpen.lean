-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.Bridge.smoothSub_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:43.262314+00:00
-- url     : https://prove2.me/submissions/83a5e0d8-3063-4494-896a-ed665b449fa7

import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Topology commutatorElement
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.Bridge
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
theorem solution {U : Subgroup (Weil h)}
    (hU : IsOpen {s : ↥(Ine (F := E) A) | ineIncl h s ∈ U}) : K.SmoothSub U := by
  have h1 : {s : ↥(Ine (F := E) A) | ineIncl h s ∈ U} ∈ 𝓝 (1 : ↥(Ine (F := E) A)) :=
    hU.mem_nhds (by simp)
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype (Ine (F := E) A : Set (G E Ω)) 1 _).mp h1
  obtain ⟨L, hL, hLu⟩ := (krullTopology_mem_nhds_one_iff E Ω u).mp hu
  refine ⟨L.fixingSubgroup, L.fixingSubgroup_isOpen, fun σ hσ hO => ?_⟩
  have hI : (σ : G E Ω) ∈ Ine (F := E) A := deg_eq_zero_iff.mp hσ
  have h2 : (⟨(σ : G E Ω), hI⟩ : ↥(Ine (F := E) A)) ∈ {s : ↥(Ine (F := E) A) | ineIncl h s ∈ U} :=
    hsub (hLu hO)
  have e : ineIncl h (⟨(σ : G E Ω), hI⟩ : ↥(Ine (F := E) A)) = σ := Subtype.ext rfl
  simp only [Set.mem_ofPred_eq, e] at h2
  exact h2
