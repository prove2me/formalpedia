-- Prove2me | Theorems.hex_47.hex_36.Thm_GlobalTheory_PairTerm_abs_lgOf_lnSym_update_sub_le
-- name    : GlobalTheory.PairTerm.abs_lgOf_lnSym_update_sub_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:48:43.102522+00:00
-- url     : https://prove2.me/theorems/473672f4-8efb-509e-be01-98e52b7a8502
-- title:
--   Pair Term: abs lg Of ln Sym update sub le
-- statement:
--   The Pair Term construction uses the abs lg Of ln Sym update sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLgOfLnSymUpdateSubLe.lean#L127-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLgOfLnSymUpdateSubLe.lean#L127-L162

import Mathlib
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfLnSymUpdateSubLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.LocM
open GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open GlobalTheory GlobalTheory.PairTerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)}
  (Y : FlagCpt Z e)

theorem GlobalTheory.PairTerm.abs_lgOf_lnSym_update_sub_le (a : ℕ → Bool) (p : ℕ) (R : Option ℝ) (x : Ln Dw) (v : HeightOneSpectrum (𝓞 F))
    (ε : TrueGeo.Ext v) (y : AlgPt Y.Y) :
    |lgOf Y (lnSym (Function.update a p false) R x) v ε y - lgOf Y (lnSym (Function.update a p true) R x) v ε y| ≤
      (if resP v = p then 1 / ((p : ℝ) - 1) + vDiff E p else 0) * (-Real.log (ε.w (resP v : AlgebraicClosure F))) := by sorry
