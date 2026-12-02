-- Prove2me | solution 1 for GlobalTheory.Ker.HeisDeriv.dRho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:03.858161+00:00
-- url     : https://prove2.me/submissions/3f06baf1-7bfc-4eb7-b551-430a189beac6

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_db.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnnihilationCreationPeriodCoordinates
import Theorems.hex_04.hex_50.Thm_GlobalTheory_Ker_HeisDeriv_hasDerivAt_translate
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_27.hex_28.Thm_GlobalTheory_Ker_zR_laws
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_T_realPoints_classicalModel_realVectorSpace
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_T_symplecticCharacter_real_finite_points_match
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear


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
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HeisDeriv
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker.HeisDeriv
theorem _root_.solution (C : Ctx S T) (B : C.Bas) (hB : C.IsB B) (G : WO S T → ℂ)
    (Φ : (Fin S.rank → Fin C.g → ℂ) → ℂ) (hΦ : Differentiable ℝ Φ)
    (hG : ∀ w, IsRealPt w → G w = gaussR C.X C.bas C.idx (C.xB B) (C.zOf (C.xB B) w) * Φ (C.zOf (C.xB B) w))
    (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (u : Fin S.rank → Fin C.g → ℂ)
    (hu : u = zR C.X C.idx (C.xB B) (Pi.single (C.m.e τ) (fun k a => conj (z a k)) : WR C.X S.rank))
    (w : WO S T) (hw : IsRealPt w) :
    Formalism.IndefR.Datum.dRho (heisO C.ψ S T) C.θ τ z G w =
      gaussR C.X C.bas C.idx (C.xB B) (C.zOf (C.xB B) w) *
        (-(π * ∑ k, hx C.X C.bas C.idx (C.xB B) (u k) (C.zOf (C.xB B) w k)) * Φ (C.zOf (C.xB B) w) +
          fderiv ℝ Φ (C.zOf (C.xB B) w) u) := by
  obtain ⟨R, -, -, -, hR1, hR2, -, -, hline, -⟩ := GlobalTheory.T.realPoints_classicalModel_realVectorSpace D S T C
  have hdom : C.xB B ∈ C.X.dom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  have hs := (GlobalTheory.Dict.hx_laws D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even (C.xB B) hdom).1
  have hE := (zR_laws D.host.E T.rank C.X C.g C.q0 C.hr C.bas C.idx S.rank C.sympl C.even (C.xB B) hdom).2.1
  have hψ := (GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C).2.1
  have hlin : ∀ (a : WR C.X S.rank) (t : ℝ) (b : WR C.X S.rank),
      zR C.X C.idx (C.xB B) (a + t • b) = zR C.X C.idx (C.xB B) a + t • zR C.X C.idx (C.xB B) b := by
    intro a t b
    have h := (zRLin C.X C.idx (C.xB B) (n := S.rank)).map_add a (t • b)
    rw [map_smul] at h
    exact h
  have hsm : ∀ (t : ℝ) (b : WR C.X S.rank),
      zR C.X C.idx (C.xB B) (t • b) = t • zR C.X C.idx (C.xB B) b := fun t b =>
    (zRLin C.X C.idx (C.xB B) (n := S.rank)).map_smul t b
  have hT := hasDerivAt_translate C.X C.bas C.idx (C.xB B) hs Φ hΦ (C.zOf (C.xB B) w) u
  unfold Formalism.IndefR.Datum.dRho heisO
  refine (hT.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
  beta_reduce
  have hw' : w + lineAt C.θ τ z t =
      R (C.realPt w + t • (Pi.single (C.m.e τ) (fun k a => conj (z a k)) : WR C.X S.rank)) := by
    rw [hline, map_add, hR2 w hw]
  have hz : C.zOf (C.xB B)
      (R (C.realPt w + t • (Pi.single (C.m.e τ) (fun k a => conj (z a k)) : WR C.X S.rank))) =
      C.zOf (C.xB B) w + t • u := by
    unfold Ctx.zOf
    rw [(hR1 _).2, hlin, hu]
  rw [hw', hG _ (hR1 _).1, hz, hline, hψ w _ hw (hR1 _).1, (hR1 _).2, ← hE, hsm, ← hu]
  rfl
end GlobalTheory.Ker.HeisDeriv
