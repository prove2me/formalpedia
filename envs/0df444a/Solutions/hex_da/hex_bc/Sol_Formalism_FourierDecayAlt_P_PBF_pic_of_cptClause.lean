-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.pic_of_cptClause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:24.560264+00:00
-- url     : https://prove2.me/submissions/f4ea2132-82b9-47b3-8b78-c8caad25f49a

import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Theorems.hex_3f.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBF_wCell_mul_GV
import Theorems.hex_69.hex_65.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_3d.hex_60.Thm_Formalism_FourierDecayAlt_P_PBE_isCompact_gN_le
import Theorems.hex_05.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx8_JF_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
open scoped ComplexConjugate ComplexOrder
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (D : RealPlaceData k r Wp Wq) {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
    (K0 : Submodule ℂ (RadSp k r D.z D.z' π π'))
    (hJc : ∀ (F : Mx k r → (Wq →L[ℂ] Wp)) (ε : ℝ), 0 < ε → (∀ (A' : ℝ) (m' : ℕ), InCC A' m' F) →
      HasCompactSupport F → (∀ g ∈ GV k r, F g ≠ 0 → ε ≤ Gf k r D.z D.z' g) →
      ∃ Φ ∈ K0, ∀ x ∈ DomR k r D.z D.z', (Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = resG k r (Fin.last r) (JF D F) x.1 x.2)
    {F : Mat k r → (Wq →L[ℂ] Wp)} {ε : ℝ} (hε : 0 < ε) (hF : JC.NiceCoef D ε F) {R : ℝ} (hR : BSR R F) :
    ∃ Φ ∈ K0, ∀ x ∈ DomR k r D.z D.z', (Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = resG k r (Fin.last r) (JF D F) x.1 x.2 := by
  classical
  let Ft : Mat k r → (Wq →L[ℂ] Wp) := Set.indicator (GV k r) F
  have hE : ∀ g ∈ GV k r, F g = Ft g := fun g hg => (Set.indicator_of_mem hg F).symm
  have hFt : JC.NiceCoef D ε Ft := Formalism.FourierDecayAlt.P.JCx2.mn_nice_congr hE hF
  have hcs : HasCompactSupport Ft := by
    refine HasCompactSupport.intro (Formalism.FourierDecayAlt.P.PBE.isCompact_gN_le k r R) fun g hg => ?_
    by_cases hgG : g ∈ GV k r
    · show Set.indicator (GV k r) F g = 0
      rw [Set.indicator_of_mem hgG]
      by_contra h0
      exact hg (hR g hgG h0)
    · exact Set.indicator_of_notMem hgG F
  obtain ⟨Φ, hΦ, hpic⟩ := hJc Ft ε hε hFt.2.1 hcs hFt.2.2
  refine ⟨Φ, hΦ, fun x hx => (hpic x hx).trans ?_⟩
  unfold resG
  have hmem := wCell_mul_GV (k := k) (i := Fin.last r) (fun a => hx.1 a) hx.2.1
  rw [Formalism.FourierDecayAlt.P.Qx8.JF_congr D (F := F) (F' := Ft) (a := 1) (fun g hg => by rw [hE g hg, one_smul]) hmem, one_smul]
end Formalism.FourierDecayAlt.P.PBF
