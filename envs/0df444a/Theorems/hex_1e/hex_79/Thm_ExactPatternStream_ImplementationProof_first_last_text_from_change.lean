-- Prove2me | Theorems.hex_1e.hex_79.Thm_ExactPatternStream_ImplementationProof_first_last_text_from_change
-- name    : ExactPatternStream.ImplementationProof.first_last_text_from_change
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:51.916086+00:00
-- url     : https://prove2.me/theorems/1e79e4d3-66a8-5ce2-99e9-fd06b573529d
-- title:
--   Text initialization when the first pattern change is last
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   Assume the first symbol differing from the pattern head is its final symbol. Suppose the bootstrap and text-phase code are correctly placed and the input state contains the prescribed sampled first record, trained top and storage. On any fixed tape this state reaches the first text read with empty input and output and the same coin position. The learned tree has height one. The reset row agrees with its initial seeded representation outside the designated second hash segment, and all written cells lie in the trained arena with space at most $$
--   B_K(n)=K\log_2 n\log_2\log_2 n.
--   $$
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.FirstLastTextReady, declaration first_last_text_from_change.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof MeasureTheory

theorem ExactPatternStream.ImplementationProof.first_last_text_from_change (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ pr bootPC phasePC readPC : ℕ} [NeZero pr] {Q : Program} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (a : ZMod pr) (hm : 1≤ P.length),P.length≤ T.length →
    T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:=seededBuild P T seed
    let L:=lvl B 1
    let j:=P.findIdx (fun x=> decide (x≠P[0]'hm))
    let g:=w/(2*hashQ (hashB σ m))
    P≠List.replicate m (P[0]'hm) → j+1=m → PatternBootstrapAt Q bootPC →
    (bootPC+199=phasePC ∨ Q[bootPC+199]?=some (.jmp phasePC)) → TextPhaseAt Q phasePC readPC →
    Q[readPC]?=some (.read 28) → ∀ (ω : Tape w) (d : Config w),d.pc=bootPC → d.input=[] → d.output=[] →
    FirstTrainingTop d σ m L.w a.val pr (patternHead L) → (d.mem 258).toNat=j →
    FirstRecordSampler d σ m (j+1) g (hashRounds ((j+2)*levelBits σ m 0) (hashB σ m)) →
    FirstPromotionStorage P T seed d → d.written⊆firstRecordArena σ m n j w g →
    ∃ z row,Reach Q ω d z ∧ IsCompleted Q z ∧ z.pc=readPC ∧ z.input=[] ∧ z.output=[] ∧
      topIndex B=1 ∧ TextPhaseReady P T seed a (Function.update (fun _=>[]) 0 row) z ∧
      (∀ u< row.length,u< countHashBits σ m 0 (lvl B 0).c ∨ 2*countHashBits σ m 0 (lvl B 0).c≤ u →
        row[u]?.getD false=(promotionInitialRow (w:=w) P T seed 0)[u]?.getD false) ∧ z.coinPos=d.coinPos ∧
      z.written⊆trainedParentArena w σ m n B (topIndex B) ∧
      (spaceBits w z:ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by sorry
