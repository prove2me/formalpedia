-- Prove2me | Theorems.hex_10.hex_45.Thm_GlobalTheory_LargePkg_pkg_of_labels
-- name    : GlobalTheory.LargePkg.pkg_of_labels
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:08:57.429177+00:00
-- url     : https://prove2.me/theorems/10450089-230f-5cb7-a48e-8123c45d2b0a
-- title:
--   Large Pkg: pkg of labels
-- statement:
--   The Large Pkg construction uses the pkg of labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LargePrimeDepthDataExistsAtPointsProof.lean#L56-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LargePrimeDepthDataExistsAtPointsProof.lean#L56-L124

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupplyExtend
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabellingInertFrobeniusNotConjStatement
import Definitions.hex_d0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeFrobeniusOrbitsLabelAtSplitPrimeStatement
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowDataSuppliedAtPairsOfPlacesStatement
import Definitions.hex_69.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximalStatement
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlaceStatement
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramifiedStatement
import Definitions.hex_76.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimeDepthDataExistsAtPointsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.LargePkg

theorem GlobalTheory.LargePkg.pkg_of_labels (hU : ∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {lv : Level H}
    {Xo : Moduli Dw lv} {c : Coeff lv} [StarRing (𝓞 E)] (hstar : ∀ x : 𝓞 E, star x = H.bar x)
    (N : NumDatum) (j : ℕ) (pl : RPl N.R → (E →+* ℂ)) (a : (E →+* ℂ) × ℕ → ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ N.R.m)
    (hpsi : ∀ z, InPsi H (pl z)) (hp : Dw.p = (N.R.sigW j).1) (hq : Dw.q = (N.R.sigW j).2) (ha : DomW Dw a)
    {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (hy : y.IsAlg) (C3 : IntChart T io y)
    {C : Type} [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C) (hι : EmbOK T V ι) {k : ℕ}
    (Y : FBChart C V (𝓞 E) (chD C3.ch)) (hY : IsBC C3 ι k Y) (hunr : ¬ (V.l : ℤ) ∣ NumberField.discr E)
    (nW : ℕ) (ν : ℝ) (hν : (ν : EReal) ≤ nuLocC C3 (eOf T V) k a nW)
    (d : ℕ) [NeZero d] (pos : RPl N.R → ℕ → RPl N.R) (sel : ZMod d → Fin 2)
    (hsel : (Even d ∧ ∀ s : ZMod d, (0 = sel s ↔ Even s.val)) ∨ ∀ s, 0 = sel s)
    (tau : RPl N.R → Fin 2 → ZMod d → (E →+* ℂ))
    (htau : ∀ z g s, tau z g s = if g = sel s then pl (pos z s.val) else ComplexEmbedding.conjugate (pl (pos z s.val)))
    (Z : Finset (RPl N.R)) (hZ : RF.IsReps (parAt N j d pos) Z) (hne : Z.Nonempty)
    (hbij : Function.Bijective fun x : Z × Fin 2 × ZMod d => tau x.1.1 x.2.1 x.2.2)
    (hfrob : ∀ z g, FrobOrd V io ι (tau z g)) (hw : ∀ z, 0 ≤ N.w j z) (s : ℕ)
    (hs : ∀ τ, 0 < Dw.mult τ → a (τ, 0) ≤ s * (V.l - 1)) (hrows : 2 * N.R.r * s * N.R.f ≤ nW) :
    ∃ Pk : RF.PkgZero (parAt N j d pos) V.l, Pk.ν = ν := by sorry
