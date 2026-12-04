-- Prove2me | solution 1 for GlobalTheory.EtaProduct.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:08:07.678492+00:00
-- url     : https://prove2.me/submissions/812743b1-024d-4dc3-8b3d-092a04298b87

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_64.Thm_GlobalTheory_HeckeTensorRead_isPlIdem_parts
import Theorems.hex_de.hex_8c.Thm_GlobalTheory_HostAdeleIso_exists_finiteAdele_equiv
import Theorems.hex_73.hex_df.Thm_GlobalTheory_PlaceIdem_exists_isPlIdem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.JoinChr
open GlobalTheory.WeilParts GlobalTheory.RatAut GlobalTheory.SplitScalar GlobalTheory.InertTrivial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.EtaProduct
theorem _root_.solution (D : D7) : ∃ ev : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), AE D →+* Q.adicCompletion D.host.E,
    (∀ Q k, Valued.v (ev Q (incA D k)) = Q.valuation D.host.E k) ∧
    (∀ y, finPart D y ∈ intAE D ↔ ∀ Q, Valued.v (ev Q y) ≤ 1) ∧
    (∀ Q y, finPart D y = 0 → ev Q y = 0) ∧ (∀ P, ∃ e, IsPlIdem D e P) ∧
    ∀ e P, IsPlIdem D e P → ev P e = 1 ∧ ∀ Q, Q ≠ P → ev Q e = 0 := by
  obtain ⟨ι, h1, h2, h3⟩ := GlobalTheory.HostAdeleIso.exists_finiteAdele_equiv D
  refine ⟨fun Q => (evalV D.host.E Q).toRingHom.comp (ι.toRingHom.comp (finPart D)), fun Q k => ?_, fun y => h2 _,
    fun Q y hy => ?_, fun P => ?_, fun e P he => (GlobalTheory.HeckeTensorRead.isPlIdem_parts D ι h1 h2 he).2⟩
  · have h4 : ι (finPart D (incA D k)) = algebraMap D.host.E _ k := h1 k
    change Valued.v (ι (finPart D (incA D k)) Q) = _
    rw [h4]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' Q k
  · rw [RingHom.comp_apply, RingHom.comp_apply, hy, map_zero, map_zero]
  · obtain ⟨e, he, -⟩ := GlobalTheory.PlaceIdem.exists_isPlIdem D ι h1 h2 h3 P
    exact ⟨e, he⟩
end GlobalTheory.EtaProduct
