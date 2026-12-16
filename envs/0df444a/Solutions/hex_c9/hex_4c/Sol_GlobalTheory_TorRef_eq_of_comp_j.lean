-- Prove2me | solution 1 for GlobalTheory.TorRef.eq_of_comp_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:12.66865+00:00
-- url     : https://prove2.me/submissions/db5109b4-594f-4c60-ba03-a02bd6fa88bd

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersionStatement
import Definitions.hex_bf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorPullback
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_9f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalizationAwayModelStatement
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCover
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_38.hex_7a.Thm_GlobalTheory_Coisotropic_isReduced_of_isNormalScheme
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_ModelSum_isReduced_of_isNormalScheme
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_80.hex_66.Thm_GlobalTheory_genericPart_dense_proOpen
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F}
    (Y : Model Xo c β) (W : Model Xo c β') (f g : Y.X ⟶ W.X) (hY : IsDedFrac β) (hW : IsDedFrac β')
    (hs : f ≫ W.s = g ≫ W.s) (hj : Y.j ≫ f = Y.j ≫ g) : f = g := by
  obtain ⟨⟨_, _⟩, -, hfr⟩ := hY
  obtain ⟨⟨_, _⟩, -, hfr'⟩ := hW
  letI := β.toAlgebra
  letI := β'.toAlgebra
  obtain ⟨-, -, -, -, -, hdom, -⟩ :=
    genericPart_dense_proOpen O c.F Y.X (Xo.XF c) Y.s Y.jQ Y.flat Y.proj Y.jQ_open Y.jQ_dense
  obtain ⟨-, -, hsep, -⟩ :=
    genericPart_dense_proOpen O' c.F W.X (Xo.XF c) W.s W.jQ W.flat W.proj W.jQ_open W.jQ_dense
  haveI := GlobalTheory.Coisotropic.isReduced_of_isNormalScheme Y.normal
  haveI : IsDominant Y.j := hdom
  haveI : IsSeparated W.s := inferInstance
  exact ext_of_isDominant_of_isSeparated W.s hs Y.j hj
end GlobalTheory.TorRef
