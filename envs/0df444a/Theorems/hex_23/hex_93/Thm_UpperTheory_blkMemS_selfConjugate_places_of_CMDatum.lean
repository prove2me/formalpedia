-- Prove2me | Theorems.hex_23.hex_93.Thm_UpperTheory_blkMemS_selfConjugate_places_of_CMDatum
-- name    : UpperTheory.blkMemS_selfConjugate_places_of_CMDatum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:56.046889+00:00
-- url     : https://prove2.me/theorems/23934789-3782-54d9-830c-b0bbabe640c5
-- title:
--   Upper Theory: blk Mem S self Conjugate places of CMDatum
-- statement:
--   The Upper Theory construction uses the blk Mem S self Conjugate places of CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/BlkMemSSelfConjugatePlacesOfCMDatum.lean#L917-L932
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/BlkMemSSelfConjugatePlacesOfCMDatum.lean#L917-L932

import Mathlib
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Definitions.hex_fc.hex_82.Def_Development_AutomorphicArithmetic_OrbitLabellings_BlkMemSSelfConjugatePlacesOfCMDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical
open Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF UpperTheory.G2 NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ

theorem UpperTheory.blkMemS_selfConjugate_places_of_CMDatum :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H)
    (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) →
    ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C)
    (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y →
    ∀ (Orb : Type) [Fintype Orb] (d : ℕ) [NeZero d] (lab : Formalism.L2.FormalSeriesBounds.LabS E C Orb d) (ha : LabSArith V io ι lab),
    ∀ (hg : LabSGeo C3 ι Y lab) (Hy : ∀ o, (Y.rawSelf (selfOfLab ha hg o)).Hyps V)
    (a : (E →+* ℂ) × ℕ → ℕ) (N n : ℕ) (plc : Fin N × Fin 2 ↪ Fin n)
    (F : ∀ o, RF.Flag (rdS Y (selfOfLab ha hg) Hy o)) (ga : Orb → ZMod d → ℕ → ℕ),
    (∀ o g t (q : Fin ((rdS Y (selfOfLab ha hg) Hy o).rkF g t)), ((F o).en g t q).2.val = q.val) →
    (∀ o, (rdS Y (selfOfLab ha hg) Hy o).Alt) → lab.j' < lab.n →
    (∀ o s k', ga o s k' ≠ 0 → 1 ≤ k' ∧ k' ≤ (rdS Y (selfOfLab ha hg) Hy o).rkF 0 s) →
    WtTieS Dw.mult lab.tau ga (fun τ i => a (τ, i)) →
    PlaneBlockProductsMemFamily lab.hd (fun o => rdS Y (selfOfLab ha hg) Hy o) N F (RF.imgFamS Y (selfOfLab ha hg) (chartLetterSystem C3 V ι a) n plc) ga := by sorry
