-- Prove2me | Theorems.hex_22.hex_6d.Thm_LateralTheory_E_LeafCoprodPf_cls_inj
-- name    : LateralTheory.E.LeafCoprodPf.cls_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:38.543641+00:00
-- url     : https://prove2.me/theorems/226da24b-aa76-59c9-991d-c88d5409c75a
-- title:
--   Leaf Coprod Pf: cls inj
-- statement:
--   The Leaf Coprod Pf construction uses the cls inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L25-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L25-L47

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
import Definitions.hex_57.hex_1d.Def_Development_EtaleCohomology_WeilConjectures_GlueOfSig
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
import Definitions.hex_01.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoprodPf
variable {C : Type*} [Category C] [Preadditive C]

theorem LateralTheory.E.LeafCoprodPf.cls_inj {K L : CochainComplex C ℤ} {ι : Type} [Fintype ι] {Kj : ι → CochainComplex C ℤ}
    (i : ∀ j, Kj j ⟶ K) (p : ∀ j, K ⟶ Kj j) (hsum : ∑ j, p j ≫ i j = 𝟙 K) (n : ℤ)
    (x : CohomologyClass K L n) (hx : ∀ j, cpre (Cocycle.ofHom (i j)) L n n (zero_add n) x = 0) : x = 0 := by sorry
