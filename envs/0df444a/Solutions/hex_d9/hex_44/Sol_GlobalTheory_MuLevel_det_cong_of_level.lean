-- Prove2me | solution 1 for GlobalTheory.MuLevel.det_cong_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:15.591493+00:00
-- url     : https://prove2.me/submissions/77645002-19e4-467c-b9df-02c53fdcff3b

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOne
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_4b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneAddSubOne
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_8a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryCharacterTrivialOnPrincipalLevel
import Theorems.hex_31.hex_49.Thm_Formalism_DivisionValues_StepBAux_span_image
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7a.hex_fe.Thm_GlobalTheory_CharFin_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_b5.hex_10.Thm_GlobalTheory_IdeleParts_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_d1.hex_03.Thm_GlobalTheory_MarkDet_det_sub_one_of_cong
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MuLevel
namespace GlobalTheory.MuLevel
theorem _root_.solution {D : D7} (V : HSp D) (N : ℕ) (hN : N ≠ 0) (k : GA D V)
    (hk : ∀ z ∈ latHat V, ∃ y ∈ latHat V, (finHom V k).1.mulVec z - z = N • y) :
    ∃ w ∈ intAE D, (finHom V k).1.det - 1 = N • w := by
  let L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E) :=
    V.L0.map (V.frame.equivFun.toLinearMap.restrictScalars (𝓞 D.host.E))
  have hL : latHat V = GlobalTheory.AdLat.hat D.host.F (L : Set (Fin V.rank → D.host.E)) := by
    unfold Formalism.L2.Pj.latHat GlobalTheory.AdLat.hat
    congr 1
    ext z
    constructor
    · rintro ⟨a, ha, x, hx, rfl⟩
      exact ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a, ha, x, hx, rfl⟩
  have hfg : L.FG := V.standardTuple_isLattice.fg.map _
  have hsp : Submodule.span D.host.E (L : Set (Fin V.rank → D.host.E)) = ⊤ := by
    have : (L : Set (Fin V.rank → D.host.E)) = V.frame.equivFun.toLinearMap '' (V.L0 : Set V.V) := rfl
    rw [this, Submodule.span_image, V.standardTuple_isLattice.span_eq_top, Submodule.map_top, LinearEquiv.range]
  rw [hL] at hk
  rw [GlobalTheory.IdeleParts.integralFiniteAdeles_eq_adelicCompletion_integers]
  exact GlobalTheory.MarkDet.det_sub_one_of_cong D.host.F L hfg hsp N hN _ hk
end GlobalTheory.MuLevel
