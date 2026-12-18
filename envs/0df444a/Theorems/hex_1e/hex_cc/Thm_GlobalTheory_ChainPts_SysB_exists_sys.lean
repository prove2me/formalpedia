-- Prove2me | Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ChainPts_SysB_exists_sys
-- name    : GlobalTheory.ChainPts.SysB.exists_sys
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:01:36.126757+00:00
-- url     : https://prove2.me/theorems/1ecc61a0-2315-5f81-ae69-062ce71a5cba
-- title:
--   Sys B: exists sys
-- statement:
--   The Sys B construction uses the exists sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianBase.lean#L362-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianBase.lean#L362-L443

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundle
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_66.hex_a6.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RangeJSubsetAbLocus
import Definitions.hex_14.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianBase
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.GroupBplus (AffOp IsPropG TorsionMap Tors)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate piMap)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
open GlobalTheory.ChainPts.DualPres GlobalTheory.GroupBplus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {h : B.X ⟶ Z.X}
  {r : ℕ} {x : Fin r → Letter Dw} {Om : AM B (𝓞 E)} {s : ∀ a : Fin Z.m, Fin r → Γ(Om.V, h ⁻¹ᵁ (Z.U a).1)}
variable [Fact p.Prime]
set_option maxHeartbeats 1600000

theorem GlobalTheory.ChainPts.SysB.exists_sys (h1 : RingExSt) (h2 : RingResSt) (h3 : RingActSt) (h4 : RingJSt) (h5 : RingRSt) (h6 : KerRSt)
    (h7 : OmegaResSt) (hH : HTSt) (h8 : RootSt) (h9 : PairSt) (h10 : FormResSt) (h11 : FormActSt) (hT : TanSt)
    (D : PrismData p) [IsLocallyNoetherian (Y Z.i).X] (hx : Function.Bijective x) (ho : ToOpen Z h)
    (k : IsEqLat Z h x true Om s)
    (hF : ∀ (U : AffOp B.X) (t : SAB H (Sp U.Bp)) (φt : t.G.left ⟶ (Y Z.i).t.G.left),
      IsGrpPullback t.G (Y Z.i).t.G (U.toX ≫ h ≫ Z.π) φt →
        ∃ lam : SecBp Om.V U →ₗ[U.Bp] Pdiv.omega t.G, Function.Bijective lam ∧ FormLink Z h x k.2.2.1.frame U φt lam)
    (hG : PropGOn Dw p h Z.t) (o : ℕ) {ζ : Γ(B.X, ⊤)} (hζ : IsPrimitiveRoot ζ (p ^ (o + 2))) :
    ∃ (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (n : ℕ) (M : 𝓞 E →+* Matrix (Fin n) (Fin n) ℤ)
      (C : ChainsBp p n o (dualA H.bar Om) Om π γ), IsRootOfP p π (p - 1) ∧ (∀ k ≤ o, IsRootOfP p (γ k) (p ^ (k + 1))) ∧
        IsSys C M ∧ SysPt Z h x (fun i => x i.rev) (isEqLat_dual k).2.2.1.frame (isEqLat_rev k).2.2.1.frame C := by sorry
