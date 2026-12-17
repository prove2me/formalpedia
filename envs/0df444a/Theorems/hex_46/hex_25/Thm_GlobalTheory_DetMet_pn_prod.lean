-- Prove2me | Theorems.hex_46.hex_25.Thm_GlobalTheory_DetMet_pn_prod
-- name    : GlobalTheory.DetMet.pn_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:28:03.134644+00:00
-- url     : https://prove2.me/theorems/462590db-6d56-5b80-bdf6-9481439d4101
-- title:
--   Det Met: pn prod
-- statement:
--   The Det Met construction uses the pn prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHeightOffBoundaryDecomposition.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHeightOffBoundaryDecomposition.lean#L16-L25

import Mathlib
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
import Definitions.hex_d2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeightOffBoundaryDecomposition
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped Classical
open GlobalTheory GlobalTheory.DetMet

theorem GlobalTheory.DetMet.pn_prod {D : D7} (O : Setup D) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (z : Pts (O.var c) σ)
    (G : EigMet O.s.T.Z (embOf O.κ.e σ)) {ι : Type} [Fintype ι] (n : ι → Letter O.S.Dw → ℤ) :
    (cxSt _).pn _ σ _ ((O.Φ.C c).met G (∑ i, n i))
      ((cxSt _).cx _ σ (((∏ i, eqn (divOf (O.Φ.C c) (n i)) (under z) : (O.var c).Fnˣ) : (O.var c).Fn)⁻¹)) z =
      ∏ i, (cxSt _).pn _ σ _ ((O.Φ.C c).met G (n i))
        ((cxSt _).cx _ σ (genAt (divOf (O.Φ.C c) (n i)) (under z))) z := by sorry
