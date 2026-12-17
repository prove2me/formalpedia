-- Prove2me | Theorems.hex_1c.hex_2e.Thm_GlobalTheory_HtGen_CoverChart_pairDet_tri
-- name    : GlobalTheory.HtGen.CoverChart.pairDet_tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:05.897914+00:00
-- url     : https://prove2.me/theorems/1c2e850e-b70d-590d-8892-491da2e37e1c
-- title:
--   Cover Chart: pair Det tri
-- statement:
--   The Cover Chart construction uses the pair Det tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameCoverTangentCompat.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameCoverTangentCompat.lean#L19-L29

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_cc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCountStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_2e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousPolysTangentBasis
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_50.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameCoverTangentCompat
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HtGen GlobalTheory.HtGen.CoverChart

theorem GlobalTheory.HtGen.CoverChart.pairDet_tri {R J : Type} [CommRing R] {m g k : ℕ} (h : J → Fin g → R) (a b : Fin m → Fin g → R)
    (T : Fin m → Fin m → R) (hT : ∀ i l, i < l → T i l = 0) (hb : ∀ i, b i = ∑ l, T i l • a l) (hk : k ≤ m)
    (σ : Fin k → J) :
    pairDet h b hk σ = (∏ l : Fin k, T (Fin.castLE hk l) (Fin.castLE hk l)) * pairDet h a hk σ := by sorry
