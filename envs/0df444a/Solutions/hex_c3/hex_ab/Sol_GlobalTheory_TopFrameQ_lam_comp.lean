-- Prove2me | solution 1 for GlobalTheory.TopFrameQ.lam_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:53.232429+00:00
-- url     : https://prove2.me/submissions/aa6213c2-3799-4127-893d-da2df3489675

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTwistPrimeInvariantCongruentFrames
import Theorems.hex_14.hex_2a.Thm_P2M_GlobalTheory_TopFrameQ_abelian__move_ff8c0d7c4c7a
import Theorems.hex_5a.hex_d2.Thm_P2M_GlobalTheory_TopFrameQ_abelian__of_basis_8ef46589d443
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f5.hex_30.Thm_Formalism_L2_Ker_single_mem_stdAt
import Theorems.hex_e6.hex_02.Thm_GlobalTheory_CharValCompare_single_mem_stdAt
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TopStep GlobalTheory.TopLaw
open GlobalTheory GlobalTheory.TopFrameQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopFrameQ
theorem _root_.solution {n' n M D : ℕ} {a : Sp E n' ≃ₗ[E] Sp E n'} {b : Sp E n ≃ₗ[E] Sp E n}
    (ha : a ∈ GLint E n' P) (hb : b ∈ GLint E n P)
    (hbc : ∀ w ∈ stdAt E n P, ((qOf P : E) ^ D)⁻¹ • (b w - w) ∈ stdAt E n P)
    (hMD : M + 1 ≤ D) (y : HomE E n' n) (hy : ∀ j, abelian₂ P n M (y (Pi.single j 1))) :
    ∀ j, abelian₂ P n M ((b.toLinearMap ∘ₗ y ∘ₗ a.toLinearMap) (Pi.single j 1)) := fun j =>
  (abelian₂.move hb hbc hMD (abelian₂.of_basis y hy (glint_mem (⟨a, ha⟩ : GLint E n' P) (single_mem_stdAt P j)))).1
end GlobalTheory.TopFrameQ
