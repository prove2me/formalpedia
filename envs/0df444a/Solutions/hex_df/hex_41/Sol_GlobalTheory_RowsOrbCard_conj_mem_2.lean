-- Prove2me | solution 2 for GlobalTheory.RowsOrbCard.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:27.312751+00:00
-- url     : https://prove2.me/submissions/333f15ec-52bd-40a6-8d98-776e78e7b0dd

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_24.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabilizerSymmMapsOrthogonal
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizer
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_RowsOrbCard_definiteInclusion_orthogonal_negativeVector
import Theorems.hex_d9.hex_54.Thm_GlobalTheory_RowsOrbCard_conj_iota
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_RowsOrbCard_conj_isom
import Theorems.hex_1b.hex_95.Thm_GlobalTheory_RowsOrbCard_gmap_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.RowsOrbCard
theorem _root_.solution (Λ : Submodule (𝓞 D.host.E) (VS D).V) (g : MulAction.stabilizer (Gz X u) (Lmap X u Λ)) :
    conj X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) ∈
      PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.stabZ (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb D (X.Fu u))
        (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u)) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ) := by
  have hz : (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (zb X u) = zb X u :=
    MulAction.mem_stabilizer_iff.1 (g : Gz X u).2
  have hL : Formalism.HermitianLatticesTheory.gmap (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (Lmap X u Λ) =
      Lmap X u Λ := MulAction.mem_stabilizer_iff.1 g.2
  have hg : ∀ x y, hb X ((((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) x)
      ((((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) y) = hb X x y :=
    ((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)).2
  refine ⟨⟨conj_isom X u _ hg, ?_⟩, (gmap_conj X u Λ _).2 hL⟩
  have e := conj_iota X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (zb X u)
  rw [hz, definiteInclusion_orthogonal_negativeVector] at e
  exact e
end GlobalTheory.RowsOrbCard
