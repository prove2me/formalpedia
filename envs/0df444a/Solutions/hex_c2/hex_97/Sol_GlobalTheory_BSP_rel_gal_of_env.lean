-- Prove2me | solution 1 for GlobalTheory.BSP.rel_gal_of_env
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:51.822747+00:00
-- url     : https://prove2.me/submissions/776d4a32-2779-49a0-a0ad-daadd6a4d662

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_4e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproductStatement
import Definitions.hex_bf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedPhiModuleOfCoproductCocycleStatement
import Definitions.hex_65.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinComparisonUnitCocycleEveryPrismStatement
import Definitions.hex_96.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComparisonMatrixPrismCoproductStatement
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHomStatement
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRealizationMatrixStratifiedPhiModuleStatement
import Definitions.hex_ed.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEqOfPowSmulComparisonMatrixStatement
import Definitions.hex_60.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscPeriodComparisonRelationMapPrismHomStatement
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopesAdicTopologicalBasisStatement
import Definitions.hex_a7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleCrystallineLattice
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_7d.hex_00.Thm_GlobalTheory_BSP_CDelta_key
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_BSP_GalD_key
import Theorems.hex_69.hex_4c.Thm_GlobalTheory_PointsKey_key
import Theorems.hex_15.hex_c2.Thm_GlobalTheory_T_discPeriod_comparison_relation_map_prismHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {τ : Ainf l} {d : ℕ}
    {ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]} {s : Seed bk d ρ τ} (ht : Height s)
    (En : Env bk bk.prism (bk.toP bk.E) (bk.toP X)) (ε : Matrix (Fin d) (Fin d) En.Q.A)
    (hε : ht.Rel (BK.hf En.inl X) En.inl En.inr (ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)))
    (S : Strat bk d)
    (hSε : ∀ (B : Obj l ↥(OL K)) (k : Hom En.Q B), S.ε (k.comp En.inl) (k.comp En.inr) = ε.map k.f)
    (g : ↥(GK K)) :
    ht.Rel (B := ainfObj K) (BK.hf bk.ι X) bk.ι ((ainfHom K g).comp bk.ι)
      ((S.ε bk.ι ((ainfHom K g).comp bk.ι)).map bk.iA) := by
    obtain ⟨σ, ⟨h1, h2⟩, -⟩ := En.univ (ainfObj K) bk.ι ((ainfHom K g).comp bk.ι)
    have hn := GlobalTheory.T.discPeriod_comparison_relation_map_prismHom l K bk d ρ τ s ht En.Q (ainfObj K) En.inl En.inl En.inr bk.ι σ
      (ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)) hε
    obtain ⟨Fk, hFk⟩ := hn.1
    have hr := hn.2 Fk hFk
    have hr' : ht.Rel (B := ainfObj K) (BK.hf bk.ι X) bk.ι ((ainfHom K g).comp bk.ι)
        ((ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)).map Fk) := by
      have key : ∀ f₁ f₂ : Hom bk.prism (ainfObj K), ht.Rel (BK.hf bk.ι X) f₁ f₂
          ((ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)).map Fk) → f₁ = bk.ι → f₂ = (ainfHom K g).comp bk.ι →
          ht.Rel (BK.hf bk.ι X) bk.ι ((ainfHom K g).comp bk.ι) ((ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)).map Fk) := by
        rintro f₁ f₂ h rfl rfl; exact h
      exact key _ _ hr h1 h2
    have e : S.ε bk.ι ((ainfHom K g).comp bk.ι) = ε.map σ.f := by
      have key : ∀ f₁ f₂ : Hom bk.prism (ainfObj K), S.ε f₁ f₂ = ε.map σ.f → f₁ = bk.ι →
          f₂ = (ainfHom K g).comp bk.ι → S.ε bk.ι ((ainfHom K g).comp bk.ι) = ε.map σ.f := by
        rintro f₁ f₂ h rfl rfl; exact h
      exact key _ _ (hSε (ainfObj K) σ) h1 h2
    have hm : (ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)).map Fk = (ε.map σ.f).map bk.iA :=
      Matrix.ext fun i j => hFk.ext (ε i j)
    have hM : (S.ε bk.ι ((ainfHom K g).comp bk.ι)).map bk.iA = (ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)).map Fk :=
      (congrArg (fun M => Matrix.map M bk.iA) e).trans hm.symm
    exact Eq.mpr (congrArg (ht.Rel (B := ainfObj K) (BK.hf bk.ι X) bk.ι ((ainfHom K g).comp bk.ι)) hM) hr'
end GlobalTheory.BSP
