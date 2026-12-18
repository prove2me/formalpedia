-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.finN_eq_drVia_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:58:06.785031+00:00
-- url     : https://prove2.me/submissions/d16b77e9-8d52-4726-9f22-644621f63e02

import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_2b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNeg
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Theorems.hex_33.hex_84.Thm_GlobalTheory_CovHt_Link_drVia_eq_stepSumVia
import Theorems.hex_a4.hex_e6.Thm_GlobalTheory_CovHt_Link_w_mul_exp_lgOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f1.hex_2d.Thm_GlobalTheory_CovHt_Link_divOf_drSym
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
namespace GlobalTheory.CovHt.Link
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (f : (Φ.C k).Y.Fn), f ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) → ∀ (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 D.what₂.LL)), (p : 𝓞 D.what₂.LL) ∈ v.asIdeal → ∀ (e : Ext v) (y : AlgPt (Φ.C k).Y), finN Φ k la v e y f = drVia Φ k la p y.1 (ioOf p e) f ^ (-Real.log (e.w p) / Real.log p) := by
  intro D A N j S κ s Φ k la f hf p _ v hv e y
  have hf' : f ∈ (Φ.C k).Y.H0 (divOf (Φ.C k) (expo S.Dw (drSym la))) := by
    rewrite [divOf_drSym Φ k la]
    exact hf
  have h := w_mul_exp_lgOf (Φ.C k) (drSym la) p v hv e y hf'
  rewrite [drVia_eq_stepSumVia]
  unfold finN
  exact h
end GlobalTheory.CovHt.Link
