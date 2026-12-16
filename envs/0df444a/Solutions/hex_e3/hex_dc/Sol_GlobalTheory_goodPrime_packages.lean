-- Prove2me | solution 1 for GlobalTheory.goodPrime_packages
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:40.308227+00:00
-- url     : https://prove2.me/submissions/7a0562e6-3058-41f6-9063-4dda2cfb1c21

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthDataExistsAtPointsProofStatement
import Definitions.hex_c5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProofStatement
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimeDepthDataExistsAtPointsProofStatement
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PackagesExistFrobeniusComplexConjugationStatement
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsPkgCsOfDegreeBoundAtInertPrimes
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AllGoodPrimeDepthDataExistProof
import Theorems.hex_57.hex_51.Thm_GlobalTheory_T_inertPrimeDepthDataExistsAtPoints_proof
import Theorems.hex_a7.hex_cf.Thm_GlobalTheory_T_largePrimeDepthDataExistsAtPoints_proof
import Theorems.hex_36.hex_72.Thm_GlobalTheory_T_packages_exist_frobeniusComplexConjugation
import Theorems.hex_58.hex_01.Thm_GlobalTheory_T_splitPrimeDepthDataExistsAtPoints_proof
import Theorems.hex_08.hex_e5.Thm_UpperTheory_exists_pkgCs_of_degree_bound_at_inert_primes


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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) →
      ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
        (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], PkgSt Xo c := by
  intro hU E _ _ _ H Dw lv Xo c _
  exact ⟨GlobalTheory.T.inertPrimeDepthDataExistsAtPoints_proof hU E H Dw lv Xo c, (GlobalTheory.T.packages_exist_frobeniusComplexConjugation hU E H Dw lv Xo c).1, GlobalTheory.T.splitPrimeDepthDataExistsAtPoints_proof hU E H Dw lv Xo c,
    GlobalTheory.T.largePrimeDepthDataExistsAtPoints_proof hU E H Dw lv Xo c, (GlobalTheory.T.packages_exist_frobeniusComplexConjugation hU E H Dw lv Xo c).2,
    (UpperTheory.exists_pkgCs_of_degree_bound_at_inert_primes hU E H Dw lv Xo c).1, (UpperTheory.exists_pkgCs_of_degree_bound_at_inert_primes hU E H Dw lv Xo c).2⟩
end GlobalTheory
