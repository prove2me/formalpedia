-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.RingRes.omega_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:58:26.691534+00:00
-- url     : https://prove2.me/submissions/c9299291-133e-409d-9e3c-689eddba2608

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_79.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapPolBCBijective
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_Conormal_IsChart_d_surjective
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
noncomputable section
open CategoryTheory NumberField WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.RingChain
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingRes
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [CommRing A'] {GG : PDivGroup p A} {GG' : PDivGroup p A'}
variable [Algebra A A'] (f : GG' ≅ GG.baseChange A')
namespace GlobalTheory.ChainPts.SysB.RingRes
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] [Algebra A R] [Algebra A' R'] {σ : R →+* R'}
    (s : SemiHom σ (GG'.baseChange R') (GG.baseChange R)) (hs : ∀ n a, s.app n (1 ⊗ₜ a) = 1 ⊗ₜ f.hom.app n (1 ⊗ₜ a))
    (w : GG.omega) :
    s.omega ((GG.toBase R).omega w) = (GG'.toBase R').omega (omegaMap _ _ f.hom ((GG.toBase A').omega w)) :=
  Subtype.ext (funext fun k => by
    obtain ⟨a, ha⟩ := AugCot.d_surjective _ (w.1 k)
    have ha' : dUnit A a = w.1 k := ha
    rw [SemiHom.omega_val, SemiHom.omega_val, SemiHom.omega_val, omegaMap_val, SemiHom.omega_val, ← ha', SemiBialgHom.cot_d,
      SemiBialgHom.cot_d, SemiBialgHom.cot_d, cotMap_d, SemiBialgHom.cot_d, toBase_app, toBase_app, toBase_app, hs])
end GlobalTheory.ChainPts.SysB.RingRes
