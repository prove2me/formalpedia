-- Prove2me | solution 1 for GlobalTheory.ClassSumSpan.ep_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:06.882359+00:00
-- url     : https://prove2.me/submissions/5f5d90d5-0c98-4734-9766-48b0e7a54a0d

import Mathlib
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RawSeriesMoveDatum
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_4e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFirstStatement
import Definitions.hex_04.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecondStatement
import Definitions.hex_c8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixthStatement
import Definitions.hex_bf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelUnitValues
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnitaryMoveSelfDualToSplitStatement
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelTensorValues
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpan
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a2.hex_55.Thm_Formalism_L2_Host_HChar_resFin_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_21.hex_25.Thm_GlobalTheory_CMLattice_exists_ideal
import Theorems.hex_05.hex_06.Thm_GlobalTheory_ClassScalarValue_exists_ideal
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_FinWeilForm_exists_isDetAt
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_43.hex_49.Thm_GlobalTheory_Mem_Chr_HChar_resFin_apply
import Theorems.hex_fb.hex_4c.Thm_GlobalTheory_PtId_exists_isDetAt
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_87.hex_e3.Thm_GlobalTheory_TrivRep_exists_ideal
import Theorems.hex_e7.hex_e1.Thm_GlobalTheory_WeilUniq_exists_isDetAt
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassSumSpan
namespace GlobalTheory.ClassSumSpan
theorem _root_.solution {D : D7} (V : HSp D) (hg : V.gram = 1) (hL : Bridge.hLat V 1 = Formalism.L2.Pj.stdLat D.host.E V.rank)
    {H : Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Geo.Tor.Level H} (c : Coeff l) {bad : ℕ}
    {B : Ideal (𝓞 D.host.E) → c.F} {epF : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E) → c.F}
    (he : EpIs (Dw := Dw) c bad B epF) (hB : ∀ cc, cc ≠ ⊥ → cc ⊔ Ideal.span {(bad : 𝓞 D.host.E)} = ⊤ → B cc ≠ 0)
    {h : GA D V} (hs : SplitOffBad V bad h) (g : GlobalTheory.ClassScalarCompare.Guard H bad (Bridge.hLat V (fin V h))) :
    epF (Bridge.hLat V (fin V h)) ≠ 0 := by
  obtain ⟨-, e, P, h1, h2, h3⟩ := hs
  obtain ⟨y, hy⟩ := GlobalTheory.PtId.exists_isDetAt h1 V h
  have hbar : (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = (GlobalTheory.IdemSupport.cO D : 𝓞 D.host.E →+* 𝓞 D.host.E) :=
    RingHom.ext fun a => RingOfIntegers.ext (H.bar_eq a)
  obtain ⟨cc, c0, c1, c2, c3, -⟩ := GlobalTheory.ClassScalarValue.exists_ideal V hg hL h e P y h1 h3 hy bad h2 1 1
    ⟨⟨continuous_const, fun _ => rfl⟩, fun _ _ _ _ _ _ => rfl⟩ (fun _ _ _ _ => rfl) (fun _ _ _ => by
      rw [Formalism.L2.Host.HChar.resFin_apply]
      exact Finset.prod_eq_one fun _ _ => rfl)
  rw [← hbar] at c1 c3
  obtain ⟨q, q0, -, q2⟩ := he _ cc g.1 g.2.1 g.2.2 c1 c3
  rw [q2]
  exact mul_ne_zero (inv_ne_zero (hB cc c0 c2)) (by exact_mod_cast q0.ne')
end GlobalTheory.ClassSumSpan
