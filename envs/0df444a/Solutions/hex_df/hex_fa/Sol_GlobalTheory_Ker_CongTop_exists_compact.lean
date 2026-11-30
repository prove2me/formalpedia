-- Prove2me | solution 1 for GlobalTheory.Ker.CongTop.exists_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:55.053129+00:00
-- url     : https://prove2.me/submissions/4e4c766d-c2ca-42eb-8811-0f54912f8b60

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_a9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFinPartMat
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArchimedeanMatrixUnitaryContinuousMultiplicative
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_07.hex_19.Thm_GlobalTheory_Member_Arch_archM_spec
import Theorems.hex_da.hex_43.Thm_GlobalTheory_Member_Arch_unit_iff
import Theorems.hex_84.hex_45.Thm_GlobalTheory_Member_infiniteAdele_bijective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cf.hex_17.Thm_GlobalTheory_StabCompact_det_gram_ne_zero
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_StabCompact_exists_compact_adele
import Theorems.hex_bf.hex_e6.Thm_GlobalTheory_StabCompact_exists_compact_entries
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.CongTop
variable {D : D7}
namespace GlobalTheory.Ker.CongTop
theorem _root_.solution (V : HSp D) (L : Lt D.host.E V.rank) (hfg : L.FG)
    (hsp : Submodule.span D.host.E (L : Set (Fin V.rank → D.host.E)) = ⊤) :
    ∃ C : Set (GA D V), IsCompact C ∧ ∀ k : GA D V, IsMov (fmt V k) L L → (k ∈ GfC V ∨ V.gram = 1) → k ∈ C := by
  obtain ⟨θ₀, hθ₀⟩ := (GlobalTheory.Member.infiniteAdele_bijective D).1
  let θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) := fun ρ => θ₀ (tauE D ρ)
  have hθ : IsInfFam θ := fun ρ => hθ₀ _
  have hsp' := (GlobalTheory.Member.Arch.archM_spec D V θ₀ hθ₀).1
  have hu : ∀ ρ h, (infMat D.sp.cm.sig V.gram (θ ρ) h)ᴴ * gramAt D V ρ * infMat D.sp.cm.sig V.gram (θ ρ) h =
      gramAt D V ρ := fun ρ h => (GlobalTheory.Member.Arch.unit_iff _ _ _).1 ((hsp' (tauE D ρ)).2.2.2.2 h)
  obtain ⟨C, hC, hCe⟩ := GlobalTheory.StabCompact.exists_compact_entries D.host.F D.host.E L hfg hsp
  obtain ⟨C', hC', hCe'⟩ := GlobalTheory.StabCompact.exists_compact_adele D θ hθ 1 C hC
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField D.host.F
  haveI : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  obtain ⟨K, hK, hKe⟩ := GlobalTheory.StabCompact.exists_compact_of_entries (AF D.host.F) D.sp.cm.sig V.gram
    (GlobalTheory.StabCompact.det_gram_ne_zero V) C' hC'
  refine ⟨K, hK, fun k h1 h2 => hKe k fun i j =>
    hCe' _ (hCe (fmt V k) ((isMov_iff V L k).1 h1).1 i j) fun ρ => ?_⟩
  have hU : infMat D.sp.cm.sig V.gram (θ ρ) k ∈ Matrix.unitaryGroup (Fin V.rank) ℂ := by
    rcases h2 with h2 | h2
    · have h3 : (infHom V k).1 = 1 := congrArg Units.val (show infHom V k = 1 from h2)
      have h4 : infMat D.sp.cm.sig V.gram (θ ρ) k = ((infHom V k).1).map (θ ρ) := rfl
      rw [h4, h3, Matrix.map_one _ (map_zero _) (map_one _)]
      exact one_mem _
    · have h3 : gramAt D V ρ = 1 := by
        unfold gramAt
        rw [h2, Matrix.map_one _ (map_zero _) (map_one _)]
      have h4 := hu ρ k
      rw [h3, Matrix.mul_one] at h4
      exact Matrix.mem_unitaryGroup_iff'.2 h4
  exact entry_norm_bound_of_unitary hU i j
end GlobalTheory.Ker.CongTop
