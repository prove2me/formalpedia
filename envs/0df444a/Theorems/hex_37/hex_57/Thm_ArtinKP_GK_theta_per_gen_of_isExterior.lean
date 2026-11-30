-- Prove2me | Theorems.hex_37.hex_57.Thm_ArtinKP_GK_theta_per_gen_of_isExterior
-- name    : ArtinKP.GK.theta_per_gen_of_isExterior
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T10:08:35.175008+00:00
-- url     : https://prove2.me/theorems/3757e570-60e3-4e70-b107-a6057add215c
-- title:
--   ArtinKP.GK.theta_per_gen_of_isExterior: intermediate lemma of the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ArtinPrimitiveRoots.exists_cutoff_exists_tsum_thetaWhittaker_sub_tsum_weylWhittaker_rotInvariant`, carved for this platform from the Lean development *the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)* by the submitter, written with Claude. The statement and its proof are that development's. It formalizes part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ArtinKP.GK`, with `open scoped MatrixGroups ComplexConjugate ENNReal Topology`, `open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots Metric`, `open ArtinKP.A ArtinKP.S ArtinKP.X ArtinKP.B1 ArtinKP.B ArtinKP.C5 ArtinKP.K ArtinKP.RF ArtinKP.N`):
--
--   ```lean
--   theorem theta_per_gen_of_isExterior : ∀ Q : Ideal (𝓞 F), Q.IsPrime → IsExterior 𝔪 Q →
--       (T.theta (ι := ι) (P := P) hG hz6).PER (g.gen Q)
--   ```
--
--   **Definitions.** The statement is written with `ArtinKP.A.CubicPkg` and `ArtinKP.A.Good` (definitions bundle `ArtinKPB000` of this split); `ArtinKP.B7.sAdd`, `ArtinKP.S.GSection` and `ArtinKP.S2.cubicSymbol` (definitions bundle `ArtinKPB002` of this split); `ArtinPrimitiveRoots.C3I.Good` (definitions bundle `ArtinKPB003` of this split); `ArtinKP.B.kubota` (definitions bundle `ArtinKPB015` of this split); `ArtinKP.T.theta` (definitions bundle `ArtinKPB016` of this split); `ArtinKP.E.Theta.PER` (definitions bundle `ArtinKPB017` of this split).
--
--   **Used by.** The proofs of `ArtinKP.GK.tau_eq_rpow_mul_coefF_mul_kir` and `ArtinKP.GR.thmE` of this split import it.
-- source:
--   the submitter, written with Claude, the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function); after part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142

import Mathlib
import Definitions.hex_31.hex_bc.Def_ArtinHecke
import Definitions.hex_22.hex_64.Def_ArtinHeckeLocalCoeff
import Definitions.hex_36.hex_b3.Def_ArtinHeckePoissonLocal
import Definitions.hex_a4.hex_97.Def_ArtinHeckeProbe
import Definitions.hex_0a.hex_76.Def_ArtinHeckeSModel
import Definitions.hex_2e.hex_d3.Def_ArtinHeckeTheta
import Definitions.hex_15.hex_29.Def_DedekindDomain_Completion_BaseChange
import Definitions.hex_24.hex_a2.Def_ExtCitation_LocalLevelResidues
import Definitions.hex_ad.hex_ac.Def_IsDedekindDomain_FiniteUnitIdeles
import Definitions.hex_12.hex_c8.Def_IsDedekindDomain_FiniteUnitIdelesOutside
import Definitions.hex_12.hex_00.Def_LanglandsTunnell_ArtinCoreCTM
import Definitions.hex_5a.hex_93.Def_M4aHerbrand_GenuineDescent
import Definitions.hex_4c.hex_79.Def_M4aHerbrand_IdeleClassVocab
import Definitions.hex_2a.hex_4f.Def_M4aHerbrand_SIdeleClassGroup
import Definitions.hex_9f.hex_b3.Def_NormIndex_AdmissibleExpOfDegree
import Definitions.hex_69.hex_ff.Def_NumberField_ArchimedeanIdeleModule
import Definitions.hex_8d.hex_3f.Def_NumberField_PlaceDecompositionAction
import Definitions.hex_c8.hex_4b.Def_NumberField_TateGlobalZeta
import Definitions.hex_fc.hex_0d.Def_ArtinKPB017

section

open scoped MatrixGroups ComplexConjugate ENNReal Topology
open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots Metric

set_option autoImplicit false
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false

namespace ArtinKP.GK

open ArtinKP.A ArtinKP.S ArtinKP.X ArtinKP.B1 ArtinKP.B ArtinKP.C5 ArtinKP.K ArtinKP.RF ArtinKP.N
  ArtinKP.B7

noncomputable section

variable {F : Type*} [Field F] [NumberField F] [IsTotallyComplex F] {𝔪 : Ideal (𝓞 F)}
  {ι : F →+* ℂ} {P : CubicPkg F}

variable (hG : Good 𝔪) {z6 : 𝓞 F} (hz6 : IsPrimitiveRoot z6 6)

section E

variable (g : AllowedGen ι 𝔪)
  (hgood : ∀ (Q : Ideal (𝓞 F)) (hQ : Q.IsPrime) (hext : IsExterior 𝔪 Q),
    C3I.Good 𝔪 (⟨Q, hQ, hext.1⟩ : HeightOneSpectrum (𝓞 F)))

include hgood in
theorem theta_per_gen_of_isExterior : ∀ Q : Ideal (𝓞 F), Q.IsPrime → IsExterior 𝔪 Q →
    (T.theta (ι := ι) (P := P) hG hz6).PER (g.gen Q) := by
  sorry

end E

end

end ArtinKP.GK
end
