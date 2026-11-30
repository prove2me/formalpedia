-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJoint.prod_dlB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:38:18.985867+00:00
-- url     : https://prove2.me/submissions/190ec1f5-20ad-4cbf-bf8f-1e2a2ed39411

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_da.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationScaledIdealMemIff
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_1a.hex_6c.Thm_Formalism_FourierDecayAlt_P_S6x2_degreeFacts
import Theorems.hex_a0.hex_e0.Thm_Formalism_FourierDecayAlt_P_unipotent_dual_lattice_covolume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField MeasureTheory Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJoint
open Formalism.FourierDecayAlt.P
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBJoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
    [∀ x, InnerProductSpace ℂ (Wq x)] (S : C.HidaSetting E Wp Wq) (hU : S6.Unram E) (hg : 0 < S.g) (i : ℕ) :
    ∏ _v : Fin S.f, KB.dlB S i 1 =
      ZLattice.covolume (J.eLat E (S6.perLat E S.g (S6.nuBlock S.G.r i 1) 1) 1) := by
  rw [unipotent_dual_lattice_covolume E hU S.g _ 1 hg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hf : S.f = S6.deg E := by
    rw [← (Formalism.FourierDecayAlt.P.S6x2.degreeFacts E).2.1, Fintype.card_congr S.pl.symm, Fintype.card_fin]
  rw [hf]
  unfold KB.dlB D.deG
  push_cast
  conv_rhs => rw [zpow_mul, zpow_natCast, pow_mul, ← mul_pow, ← mul_pow]
  rw [div_div_eq_mul_div]
  congr 1
  ring
end Formalism.FourierDecayAlt.P.PBJoint
