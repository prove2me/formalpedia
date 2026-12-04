-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DefiniteTransport.finite_rat_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:44.040421+00:00
-- url     : https://prove2.me/submissions/0f967371-9ea1-44bf-998c-2c49f6d8d86a

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_83.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryGroupCompactQuotient
import Theorems.hex_6b.hex_71.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_isCMExt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_Mass_finiteClasses_unitary
import Theorems.hex_46.hex_cd.Thm_GlobalTheory_Mass_isCompact_stdLevel
import Theorems.hex_be.hex_f3.Thm_GlobalTheory_Mass_isOpen_stdLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
noncomputable section
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.DefU.ClassFin GlobalTheory.LFun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DefiniteTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DefiniteTransport
theorem _root_.solution (H : Matrix (Fin n) (Fin n) E) (hnd : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND (sg E) H)
    (hd : IsTotDef (sg E) H) (g : HH H) :
    {t : HH H | t ∈ GlobalTheory.Mass.ratIn (AFr E) (sg E) H ∧ g⁻¹ * t ∈ GlobalTheory.Mass.stdLevel (sg E) H}.Finite := by
  have hK := GlobalTheory.Mass.isCompact_stdLevel (sg E) H hnd.2
  have hf := GlobalTheory.Mass.finiteClasses_unitary isCMExt hnd hd hK (GlobalTheory.Mass.isOpen_stdLevel (sg E) H)
  haveI := hf.2 1
  have h0 : (Subtype.val '' stabAt (GlobalTheory.Mass.ratIn (AFr E) (sg E) H) (GlobalTheory.Mass.stdLevel (sg E) H) 1).Finite :=
    (Set.toFinite _).image _
  by_cases hne : ∃ t₀ : HH H, t₀ ∈ GlobalTheory.Mass.ratIn (AFr E) (sg E) H ∧ g⁻¹ * t₀ ∈ GlobalTheory.Mass.stdLevel (sg E) H
  · obtain ⟨t₀, ht₀, hg₀⟩ := hne
    refine (h0.image fun x => t₀ * x).subset fun t ht => ?_
    refine ⟨t₀⁻¹ * t, ⟨⟨_, mul_mem (inv_mem ht₀) ht.1⟩, ?_, rfl⟩, by group⟩
    have := mul_mem (inv_mem hg₀) ht.2
    change 1⁻¹ * (t₀⁻¹ * t) * 1 ∈ GlobalTheory.Mass.stdLevel (sg E) H
    convert this using 1
    group
  · refine Set.finite_empty.subset fun t ht => hne ⟨t, ht⟩
end GlobalTheory.CompanionTheory.DefiniteTransport
