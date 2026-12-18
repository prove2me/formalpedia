-- Prove2me | solution 1 for GlobalTheory.ChainDesc.UpLocJ.crd_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:26:06.215036+00:00
-- url     : https://prove2.me/submissions/2169f880-e35f-4d52-9533-e7bd730f4886

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_96.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverAdditive
import Theorems.hex_67.hex_b8.Thm_GlobalTheory_ChainDesc_UpLocJ_piMap_mem_baseOf
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_eb.hex_84.Thm_GlobalTheory_ChainDesc_IsCov_isAffineOpen
import Theorems.hex_db.hex_53.Thm_GlobalTheory_ChainDesc_IsCov_map_cst
import Theorems.hex_89.hex_6b.Thm_GlobalTheory_ChainDesc_crd_resM
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.UpLocJ
namespace GlobalTheory.ChainDesc.UpLocJ
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : GlobalTheory.Vert.Model O} {Λ : Type}
    [CommRing Λ] {h : ℕ} {π : Γ(B.X, ⊤)} {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {f : GlobalTheory.Vert.Model.Hom B' B}
    {g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp} {E : B'.X.Modules} {ι : E ⟶ freeModule B'.X (Fin h)}
    {Q : AM B' Λ} {t : E ⟶ Q.V} (hC : IsCov f g) (hQ : IsQuot M ι (baseOn h (f.f.appTop π)) Q t) {U U' : AffOp B.X}
    (hle : U'.1 ≤ U.1) {x : Γ(E, f.f ⁻¹ᵁ U.1)} {x' : Γ(E, f.f ⁻¹ᵁ U'.1)}
    (e : t.app _ x' = resM Q.V (f.f.preimage_mono hle) (t.app _ x)) :
    piMap (g U') (Fin h) (crd ι _ x') - piMap (AffOp.res hle) (Fin h) (piMap (g U) (Fin h) (crd ι _ x)) ∈
      baseOf (cstBp U' π) h := by
  have hp := f.f.preimage_mono hle
  have e3 : t.app _ (x' - resM E hp x) = 0 := by
    rw [map_sub, GlobalTheory.Twist.app_resM, e, sub_self]
  have e4 := piMap_mem_baseOf (g U') (((hQ.2 _ (hC.isAffineOpen U')).2.1 _).1 e3)
  have e5 : piMap (g U') (Fin h) (crd ι _ (x' - resM E hp x)) =
      piMap (g U') (Fin h) (crd ι _ x') - piMap (AffOp.res hle) (Fin h) (piMap (g U) (Fin h) (crd ι _ x)) := by
    rw [(crd ι _).map_sub, (piMap (g U') (Fin h)).map_sub, crd_resM]
    exact congrArg _ (funext fun i => hC.2.2.2.2 U U' hle _)
  rw [← hC.map_cst U' π, ← e5]
  exact e4
end GlobalTheory.ChainDesc.UpLocJ
