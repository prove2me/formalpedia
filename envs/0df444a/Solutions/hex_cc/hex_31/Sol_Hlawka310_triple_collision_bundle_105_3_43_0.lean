-- Prove2me | solution 1 for Hlawka310.triple_collision_bundle_105_3_43_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:30:34.045475+00:00
-- url     : https://prove2.me/submissions/feee806f-78e5-4230-8de5-6b35818bcda5

import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness


private theorem HlawkaSchatten.MiddlePrimal.ClippedChartTree.sound : ∀ {n ns nc nb : Nat} {M : HlawkaSchatten.MiddlePrimal.ClippedChartReplay n ns nc nb} {p : Real} {a b q : Rat}
  {grid : HlawkaSchatten.Threshold.PowerGrid n} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3},
  @HlawkaSchatten.MiddlePrimal.ClippedReplayFacts n ns nc nb M p a b q grid X →
    ∀ {R : HlawkaSchatten.MiddlePrimal.RatioRanges},
      R.Contains X
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.orders n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M))
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.signs n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M)) →
        ∀ (tree : HlawkaSchatten.MiddlePrimal.ClippedChartTree ns nc nb),
          @Eq.{1} Bool (@HlawkaSchatten.MiddlePrimal.ClippedChartTree.check n ns nc nb M R tree) Bool.true → False :=
  Hlawka310ClippedReplay.Facts.clippedTreeSound Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.RatioRanges.start_contains : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    (HlawkaSchatten.MiddlePrimal.tailRatioRanges
          (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))).Contains
      X o s :=
  Hlawka310ClippedReplay.Facts.startContains Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.chartFacts_of_triangle_powers : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {a p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) a →
    @LE.le.{0} Real Real.instLE a p →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@Rat.cast.{0} Real Real.instRatCast θ.k) →
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
            (@Rat.cast.{0} Real Real.instRatCast θ.d) →
          @LT.lt.{0} Real Real.instLT (@Rat.cast.{0} Real Real.instRatCast θ.A)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) →
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@Rat.cast.{0} Real Real.instRatCast θ.firstTail)) →
              @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                      (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                    (@Rat.cast.{0} Real Real.instRatCast θ.secondTail)) →
                @LE.le.{0} Real Real.instLE
                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                        (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                    (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                        (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                      a) →
                  @LE.le.{0} Real Real.instLE
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                            (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                          (@Rat.cast.{0} Real Real.instRatCast θ.secondTail))
                        a) →
                    HlawkaSchatten.DiagonalCutoff4.OrderedChart p (@Rat.cast.{0} Real Real.instRatCast θ.k)
                        (@Rat.cast.{0} Real Real.instRatCast θ.A) (@Rat.cast.{0} Real Real.instRatCast θ.d) X o s →
                      HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s :=
  Hlawka310ClippedReplay.Facts.chartTrianglePowers Hlawka310.clippedReplaySoundness

@[simp] private theorem HlawkaSchatten.MiddlePrimal.dot_zero : ∀ (z : Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) → Real),
  @Eq.{1} Real
    (HlawkaSchatten.MiddlePrimal.dotForm
      (@OfNat.ofNat.{0} HlawkaSchatten.MiddlePrimal.FrameForm (nat_lit 0)
        (@Zero.toOfNat0.{0} HlawkaSchatten.MiddlePrimal.FrameForm
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) (fun a => Rat)
            fun i => @MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring))))
      z)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  Hlawka310ClippedReplay.Facts.dotZero Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.ordered_chart_small_row_bank : ∀ {p K : Real} {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@Rat.cast.{0} Real Real.instRatCast θ.k) →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Rat.cast.{0} Real Real.instRatCast θ.d) →
        @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast θ.A)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 401523)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 401523) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 401522) (instOfNatNat (nat_lit 401522)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 401521) (instOfNatNat (nat_lit 401521)))))))
                (@OfNat.ofNat.{0} Real (nat_lit 500000)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 500000) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 499999) (instOfNatNat (nat_lit 499999)))
                      (@Nat.instNeZeroSucc
                        (@OfNat.ofNat.{0} Nat (nat_lit 499998) (instOfNatNat (nat_lit 499998))))))))) →
          @LT.lt.{0} Real Real.instLT (HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
            HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K →
              And
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                    (HlawkaSchatten.DiagonalCutoff4.signedPair X s i
                      (o i
                        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                            (nat_lit 0))))))
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LE.le.{0} Real Real.instLE
                    (@HlawkaSchatten.LinearCertificate.Row.eval
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                      (HlawkaSchatten.MiddlePrimal.smallRow310Rule i) (HlawkaSchatten.MiddlePrimal.chartPoint p X))
                    (@Rat.cast.{0} Real Real.instRatCast
                      (@HlawkaSchatten.LinearCertificate.Row.bound
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                        (HlawkaSchatten.MiddlePrimal.smallRow310Rule i)))) :=
  Hlawka310ClippedReplay.Facts.orderedSmallRows Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.Threshold.rational_rpow_lower : ∀ {x y p : Rat} (a b : HlawkaSchatten.Threshold.LogWitness),
  a.Valid x →
    b.Valid y →
      @LE.le.{0} Rat Rat.instLE (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))) p →
        @LE.le.{0} Rat Rat.instLE (@Int.cast.{0} Rat Rat.instIntCast (@Prod.snd.{0, 0} Int Int b.bounds))
            (@HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul) p
              (@Int.cast.{0} Rat Rat.instIntCast (@Prod.fst.{0, 0} Int Int a.bounds))) →
          @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast y)
            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
              (@Rat.cast.{0} Real Real.instRatCast x) (@Rat.cast.{0} Real Real.instRatCast p)) :=
  Hlawka310ClippedReplay.Facts.rationalPowerLower Hlawka310.clippedReplaySoundness




namespace HlawkaSchatten.MiddlePrimal

private theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

private theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

end HlawkaSchatten.MiddlePrimal



open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal


open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _


private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]


@[simp] private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]


private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)


private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i


end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalCutoff6

private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]

private theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel

private theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel

private theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel



end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

private theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)


private theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure


private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]


end HlawkaSchatten.DiagonalCutoff4




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked105

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[929834718945614147475998672668496619749034077799382975114392149154803205945334838918329618322790263769553729261071697236417604550455576386740384502092364104712218054880888419867105784050926733938761575898350777139913400271467187278056976080824849389676551693679452639320207154096678893453502389786027305865135336893152487926491170161960434389167839490453146657213710551402272679668524705500677202262795562974320784,
  619021225851055105667416654614861758449225709517551887437683176380815003883607836892965332361825676673484526830668673908667477264696258583244781160974688427287788810488530217864664101987882980086888208212452102445993063096593267344099849048820094420075348797487661619639374902216674933531605540231713031338416346707864507966383380021814536674385516158574004371054093480043884073540894739865916224447032593001216370,
  698754066316864051860479831323956924350153718407654665805274078667283460522446313292261373190571469542281271307383717719742438889725290957486901916504368848729704589073167685514909999950847263617462175993093473605421730218056400538498294699241805428899791973078571752329096257298730672525864094929867023483744748893697764880428496299064945038874449730756245605363689723768178158794454233848272845971529266111104346,
  816174579805175707500739443787881188000081219453751971582213040876246862422728761130446755915095486690837303582282292953779954386387161346498635860905787688270203071369002358442382376416447411611331064345963839430212779045722823765328952998347926077772912639232366724288341940490742136627507668939822746819514916571068477094744846210641959261472193373138150046559354391285024000061460991904283004606173733130774671,
  819308861268995157303645769662884532465957124189425644368198800522313563961787998549097117698837610725236656151602514574420547050101762374099588404669902616315906310034774456905042795704128345636720419387796708750650044121114051768167881193760573812106249883594486775199354337897727153285669489686227878026152895187593970160158208308011987737725228578092846110160282520940639236793383827340920235768292524555005944,
  873313790943807043420957984533011844609685078865665403659794018795917149494911383514180285665356021362140245688943920179413262831091559068669012124986681467168430810251251516547830659476908000519120048270276768675210819495957497718343135264498810842829527867821996448492470446519668242031695088672761587747143852676219226589459358620421100533247439154388352333668474229034736641409802135484030831947787353573372176,
  246705710728588782044911664344559726353736911276864223466942685109478412768904]

private def model : ClippedChartReplay 64 99 21 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 99 21 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 11 2579121121623377702900546904224437384662739258311894751045931217670190068446602361113762162412723112211920508547147144382623870226472841496410299727592829617256142667905 (-27029270703864885639/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709484423569923083943066675040462586705632420973811914129118597824508302988982884434742643964726183409177441828501922304802759070300408981899779383508284155017056886093371995858424079100969187110404899106391347682274777856358711313544867638186113 (-116887180145886303003/31250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2915274716658108214071131664006036192993802860698671090552061136822683181133533218862955966449399791699518115780012291469158946450736156542743361782268357843294618388059942601274338306115665993284188542957075963444203215855926002613489378976370817 (-936127837199781295557/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 11 3225851957974399321299090652012795459908680109659871025529947307899757130903809318170064971333821868626904447671960478514987611834918505093535015495321429712173657645185 (-46786151753989311483/12500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2652559011323937522006278741444962493902066015857206434739638380823504047158960342496058703202134346360464743298730470442969303346854593443396605156534383629083313452160309569855574366811881902318763997339718356478239114254722561759461061006065793 (-933340938425816185581/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1747786838215266475361877417763631720099124903868750528923689228848440684898805027421631382054251743498804939269090716458789527385562129400098365180751084599114839563315645413793789589427743522743038652522390920577073207320616753184860218047320193 (-229855872120057273891/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1318794295163311230270172726856811182157164005270404011068131383130412526544478344624361191945501824287231487175618656937846320755635784368619561487543851421451314341919162941795266558237145451930998356693995633846344622334846319090173672716861569 (-909704659008491316729/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2175978594408920971019516796526986202867506369057209108424619096397242932840932472891042377964598325688045057116053021364235046712987371964521094775994035298889185804578715356452186783627112251131833859360222435903392610221692753265477518523277441 (-939501458928402609/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1549792183313194881988292613130917409365831467754200580080758347715390932469695248975114634086427088699740193875869488500916907599888450067262762160097379738750423126141675489518779030407574058679691695743352742315541867294062173634701705388191873 (-234792332396142785133/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1324786287539195680994095662924791353670270496742200845020044794079607579620699166217241282196668303606114020839828632200004899325134937422321165142365122801680383507203932422158646458992459861335420072396594633641504241079070263636914281005289734 (-187351717493241093993/50000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2643340846027520423302218731448765275737735448271008120254564991982105129319092189248291810572120139736388291538978115066194882414213679273222847694252034837020691891881417282018246858388680801382954271376286020326013793494612397217082441781416065 (-29206307809713278703/7812500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1703849259456373698951159589420086873151697616846406043314435307354846548589787269249811754328836606488357831105729718576696373728578738736562091499070596592635933934363057530164062465669393420604163691495110785015359589333906635436168347988693121 (-91800544226373344613/25000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1661624500857995540960080700301856620887859145874427924372534894200808860349504271220893822525591607217429004683176941244349066750526685058934814082691986952684818661901814892372371929466571222505676204236129046902945843951169183911486841592139905 (-9078438310175991423/2500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2038729629131180241763746585337109174381946466505769499668523912397774807331324571599871789070075342940395692723490982632263676625131222305233292499739251164986875795878486994393990072184048215483173452052903247975313442691644008723832430225027201 (-939962598248963709/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1467678007936897980994019433796981973085844689487693852510120191876010059238298585129908858057508182660956133002291036945893810817075747286086368793243993038608596815280686547273753977702194216610964077998624745653265655282504041368609727863984257 (-469545459085766994999/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1477088972619378358488522312251487220423133550250990039990639334065436401698288954399730187273472289056790208009387317213050471577330251760288003396111564756515375604709723183266057082084301184732510977140488510188772399249904445345701414324875526 (-187271422210476324831/50000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 13 68783533616682920922651875252107389247027236887563863703557716345478726903031193439336194131232667409766934257298039726589372821737484894860856428402715080376903169774415473557327816270475779097444481 (-187311212865992394939/50000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1073237865423421581134868320265681239693272538913320752119563481047209621303917847153463193494322481489553239852582695839213558285748782382799946111815195527371019098296863103185389344156945103344553923657996859108378996097005208017338687307272321 (-233274750050495630841/62500000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1178194340069871874909271312141491138433181021272633231590557269090948848062409933071830989611632200257875749630583942993236442841521017616760197267238372298429574482107284267043596297991122580756654103769133532793470231966654657627581608753795201 (-1873709236885546431051/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072226228655613780228460459198006495067738711707042020971629621030189379455914790891780091471376997334453021119574817340030563205533275011263736951651900400146884993979631527608433607181219461435514162300766690565264621182397264169750780314927233 (-938411333814297514473/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 989568479868379925877825340812817208527173744883245782229163404139848777018896585583033272644053677644016421934795060358950182211542854920826607586574021537188205018437036744736358551829300157180657735659154162876395734939796965900160947099103361 (-232781542606723367721/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1028428209355046384398242018649089639946373982788451637017976961770668470353139949292873927780821475644740454501253287157282769326108849841440303673983846455516483732114031152206841736498428026003272742201952894531044661568462773116891530985844998 (-234369394940002966989/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 348555009367066997106923466023852946324260752062949333446788801160387980137580198883366125962403656753965128757840475183132438852699193010034166697281089286383213538813606467657092133447256576378387617095370468682016898489143242689191158271811846 (-94079184336402464883/25000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2227525341372190915405569750178212415381178833858647146097561014825940837011399577291257207107876166505936537176852336696070309566628965968669779887941669386966981314371431409588696622894982257845777307154017208280222776404295360103526954318823553 (-117361480984858473/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 31110023130217213505885326205745657183515578855988147889348557746011497811322803611225308740613314841408697313110626582021067572964732993108178465926777199439508016471913086767611572237850846504185986 (-1866454747575093309813/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1023634245587913948425752885369476779025162159617619533153863511012580954562797175878514093589436550908374710338378529057169080200723918793635529816185106564728607976342690372584683966361248196119688599513564928002290368986156909058005045851816065 (-937976391559551939987/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 898254137625247994956709278309979802727162065008248371830331835369291823823708698320107307483826176532888322854333600524501255414384251653366606906401259488035916434760453743529610327018762107741298093756216692951255901594359314736848628098334982 (-29185083392247418917/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 34104801167283723602615940286382779925464300354817269048472500279811500957517534692350466846689226664201511659471982629944283493285348657253657013541507904049715842457643510051322763105017368657617158 (-116595930300655229673/31250000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤99) (j : Fin n) :
    Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough99 : ∀ j : Fin 35,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h99 : j.val<99
  · let offset : Fin 35 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough99 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 99 21 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 11 2579121121623377702900546904224437384662739258311894751045931217670190068446602361113762162412723112211920508547147144382623870226472841496410299727592829617256142667905 (-27029270703864885639/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709484423569923083943066675040462586705632420973811914129118597824508302988982884434742643964726183409177441828501922304802759070300408981899779383508284155017056886093371995858424079100969187110404899106391347682274777856358711313544867638186113 (-116887180145886303003/31250000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 16 2915274716658108214071131664006036192993802860698671090552061136822683181133533218862955966449399791699518115780012291469158946450736156542743361782268357843294618388059942601274338306115665993284188542957075963444203215855926002613489378976370817 (-936127837199781295557/250000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 11 3225851957974399321299090652012795459908680109659871025529947307899757130903809318170064971333821868626904447671960478514987611834918505093535015495321429712173657645185 (-46786151753989311483/12500000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 16 2652559011323937522006278741444962493902066015857206434739638380823504047158960342496058703202134346360464743298730470442969303346854593443396605156534383629083313452160309569855574366811881902318763997339718356478239114254722561759461061006065793 (-933340938425816185581/250000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 16 1747786838215266475361877417763631720099124903868750528923689228848440684898805027421631382054251743498804939269090716458789527385562129400098365180751084599114839563315645413793789589427743522743038652522390920577073207320616753184860218047320193 (-229855872120057273891/62500000000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 99 21 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1318794295163311230270172726856811182157164005270404011068131383130412526544478344624361191945501824287231487175618656937846320755635784368619561487543851421451314341919162941795266558237145451930998356693995633846344622334846319090173672716861569 (-909704659008491316729/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2175978594408920971019516796526986202867506369057209108424619096397242932840932472891042377964598325688045057116053021364235046712987371964521094775994035298889185804578715356452186783627112251131833859360222435903392610221692753265477518523277441 (-939501458928402609/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1549792183313194881988292613130917409365831467754200580080758347715390932469695248975114634086427088699740193875869488500916907599888450067262762160097379738750423126141675489518779030407574058679691695743352742315541867294062173634701705388191873 (-234792332396142785133/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1324786287539195680994095662924791353670270496742200845020044794079607579620699166217241282196668303606114020839828632200004899325134937422321165142365122801680383507203932422158646458992459861335420072396594633641504241079070263636914281005289734 (-187351717493241093993/50000000000000000000:ℚ) true))))

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 99 21 4 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 99 21 4 :=
  .split 1 true packedTree3 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 99 21 4 :=
  .split 2 true packedTree2 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 16 2643340846027520423302218731448765275737735448271008120254564991982105129319092189248291810572120139736388291538978115066194882414213679273222847694252034837020691891881417282018246858388680801382954271376286020326013793494612397217082441781416065 (-29206307809713278703/7812500000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 16 1703849259456373698951159589420086873151697616846406043314435307354846548589787269249811754328836606488357831105729718576696373728578738736562091499070596592635933934363057530164062465669393420604163691495110785015359589333906635436168347988693121 (-91800544226373344613/25000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 99 21 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1661624500857995540960080700301856620887859145874427924372534894200808860349504271220893822525591607217429004683176941244349066750526685058934814082691986952684818661901814892372371929466571222505676204236129046902945843951169183911486841592139905 (-9078438310175991423/2500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2038729629131180241763746585337109174381946466505769499668523912397774807331324571599871789070075342940395692723490982632263676625131222305233292499739251164986875795878486994393990072184048215483173452052903247975313442691644008723832430225027201 (-939962598248963709/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1467678007936897980994019433796981973085844689487693852510120191876010059238298585129908858057508182660956133002291036945893810817075747286086368793243993038608596815280686547273753977702194216610964077998624745653265655282504041368609727863984257 (-469545459085766994999/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1477088972619378358488522312251487220423133550250990039990639334065436401698288954399730187273472289056790208009387317213050471577330251760288003396111564756515375604709723183266057082084301184732510977140488510188772399249904445345701414324875526 (-187271422210476324831/50000000000000000000:ℚ) true))))

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 99 21 4 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 99 21 4 :=
  .split 2 true packedTree9 packedTree12

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 13 68783533616682920922651875252107389247027236887563863703557716345478726903031193439336194131232667409766934257298039726589372821737484894860856428402715080376903169774415473557327816270475779097444481 (-187311212865992394939/50000000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 99 21 4 :=
  .leaf (decodeClippedLeaf 16 1073237865423421581134868320265681239693272538913320752119563481047209621303917847153463193494322481489553239852582695839213558285748782382799946111815195527371019098296863103185389344156945103344553923657996859108378996097005208017338687307272321 (-233274750050495630841/62500000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 99 21 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1178194340069871874909271312141491138433181021272633231590557269090948848062409933071830989611632200257875749630583942993236442841521017616760197267238372298429574482107284267043596297991122580756654103769133532793470231966654657627581608753795201 (-1873709236885546431051/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072226228655613780228460459198006495067738711707042020971629621030189379455914790891780091471376997334453021119574817340030563205533275011263736951651900400146884993979631527608433607181219461435514162300766690565264621182397264169750780314927233 (-938411333814297514473/250000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 99 21 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 989568479868379925877825340812817208527173744883245782229163404139848777018896585583033272644053677644016421934795060358950182211542854920826607586574021537188205018437036744736358551829300157180657735659154162876395734939796965900160947099103361 (-232781542606723367721/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1028428209355046384398242018649089639946373982788451637017976961770668470353139949292873927780821475644740454501253287157282769326108849841440303673983846455516483732114031152206841736498428026003272742201952894531044661568462773116891530985844998 (-234369394940002966989/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 348555009367066997106923466023852946324260752062949333446788801160387980137580198883366125962403656753965128757840475183132438852699193010034166697281089286383213538813606467657092133447256576378387617095370468682016898489143242689191158271811846 (-94079184336402464883/25000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 99 21 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 99 21 4 :=
  .split 1 false packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 99 21 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2227525341372190915405569750178212415381178833858647146097561014825940837011399577291257207107876166505936537176852336696070309566628965968669779887941669386966981314371431409588696622894982257845777307154017208280222776404295360103526954318823553 (-117361480984858473/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 31110023130217213505885326205745657183515578855988147889348557746011497811322803611225308740613314841408697313110626582021067572964732993108178465926777199439508016471913086767611572237850846504185986 (-1866454747575093309813/500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 99 21 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1023634245587913948425752885369476779025162159617619533153863511012580954562797175878514093589436550908374710338378529057169080200723918793635529816185106564728607976342690372584683966361248196119688599513564928002290368986156909058005045851816065 (-937976391559551939987/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 898254137625247994956709278309979802727162065008248371830331835369291823823708698320107307483826176532888322854333600524501255414384251653366606906401259488035916434760453743529610327018762107741298093756216692951255901594359314736848628098334982 (-29185083392247418917/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 34104801167283723602615940286382779925464300354817269048472500279811500957517534692350466846689226664201511659471982629944283493285348657253657013541507904049715842457643510051322763105017368657617158 (-116595930300655229673/31250000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 99 21 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 99 21 4 :=
  .split 2 true packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 99 21 4 :=
  .split 0 false packedTree14 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 99 21 4 :=
  .split 2 true packedTree13 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 99 21 4 :=
  .split 1 true packedTree8 packedTree25

private theorem packedTree26OK : packedTree26.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 99 21 4 :=
  .split 2 false packedTree1 packedTree26

private theorem packedTree27OK : packedTree27.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 99 21 4 :=
  .split 1 false packedTree0 packedTree27

private theorem packedTree28OK : packedTree28.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree27OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree28 from rfl]
  exact packedTree28OK

private theorem numeric310Collision105S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision105S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision105S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked105




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked3

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[266085727643488717274110414925664668863614353424254109796675027114334809087104471747446318648719118135910784754873849956412337546990073948552724312969432418780684692033869259885654129154303140124345669736133104579304253917876950293175419138683543647153300884986340795503193517997451953857019346134113439020498160184864497531064841863827389241284078624673570815246315419162025719941710359554446135965622328611416511,
  608960524751894089928363333273976960785976269408334070455927027797620062990057981314642876465088615949234897340514083291923318834987742155430355005145497657497966895066822110032315443290565659903248025662941678445721175688594048493362984536446777112203061350586621395041499591105452145160830390240974076287718910750798690360891487206322181012570071549659471721189996018913931146793011302798920826917794248934975903,
  613050093417421793992404997967404027106325358907373824139724566431419049288349206225422283524695849606779408994769484520578841109388217777651065170055469709635162903844481996714197454136860032691867313351622519990549416992435063957045416721158232652792747415604981280480050636047941879530757321865167927505633115321912334510817789404875524016452089246814839180541780895797554589959163961045568437374997189536529349,
  286043556505248476113977687556337189900618202859844868912148807151655048618311260243156300373476954823092031733149186432478184719532091734642325130017395903073688740985677654961315703713668033362019725865830049280519621923253337703932534785222087352940557124990156860504861028753167302355033621299798177905645978357450312040559513567274574663125654440356202618239301467843082508468206658389965541124687045213450850,
  536481875926336860853337449210103990499487400039390224860240066079330011374584050290922614999182796880624098471041531457397924213285153028073055592130759608422442964967949290026088399952995626338354925815085352122614745029832629029932764178960284476382390587507146096635604686909108861974929420402647848416766344801674208804038150938198238736005148907791275395775234521336844089720302048597204337959334050498287032,
  889676039699866932035652138231900405810837093644760732431004289684194417422692232382591647891497750394887159137618262420624417537741537192970720921370930191580506701589696797173743895361956507514990230507344903079605727494695670294444344451688988906248038320750192864956913521127727679890027047080445320599929565280408858444395835592082706527732449142349780933077735856062966076063495092779786607588354264937764997,
  951822887243779739000514951113100389009238339869656580328911831158766051239848084421391823239626936986567389348655009334456713583870285463438610885171001715587684452251568504080666884924652522209931093350611585564923806074291323864581735204353697702273782594196037539881258981178636011201036493835451583971673049064262214592510044721740049216262329595416934227568991213271367221818965584410379311512512887984105642,
  7432379197358515712983343333855720403576514837397428750450561699452556215353033753026792573413042728427574274487383001342133342833672364234813127195527107693440316382415606714030663]

private def model : ClippedChartReplay 64 119 23 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 119 23 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 12 2071212071649583501396976762828104585614637764386478311251721278547823052480294177662748431995715314875006351336358131648522681086705530220586033909738537452142974617034213853336993922 (-183483987167507169/50000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 483103194377109196368397841041091790808938647094669069281572117758391933492214559705507964521356900344045151104612621844733685870538242397701144040700043132444339394307854129975907911026648544119304845492431726862961643207480008716909478935531778 (-921755221650311341263/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1381232071590778385752924342415856567668611629257934444871520573821919742045616126322704732752689956666454114137861416948200359641660247643227392724194664631035120081990102280593471565441485968691900164363960288668944045768929862724204929138311298 (-1878310939876538381619/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895450851333193890974014426754276009544946619086319532712170164815833751319618589805294081575316963506500007864250854016097263564651290447656258712443827018413641301401193756218063111328182771739506959206225249669992643425229025284005480696402182 (-1881529351829475159969/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1392957201938507017480898416693375205182419549168066662008270490169128623189349932778498076854625132700525540255582183444465547940605261491835034784955375256665447333049906850927198281355656646387325038350403308859921600272595523816317251443654915 (-185763351501635164251/50000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 526233578732584114106686321518643083509828217435367385504392664201153148430877628480535448405275808846566910996895944886125939576580355886684008427320829842923996369995773671232829232516483352090717234614270975583760143972692048874128741351981316 (-230339718002044020261/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1310414841057279968096672449441404241234718224708297697291187697067699461334688422423925888540647096668957739842078577105635668685485063186257667494803842156255631851191593828673504860092417251730860415748575921198023819609099716546384738819420290 (-1866375165805001023659/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1701820880722208124976931022904336121235300487788445360784657724608000065219571871534595503299157157176897921152407319821630156233563947361166691904266768899491702024891425872133395862727300571596506613169254815924165383604029698959834481925538052 (-470459736818117745801/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1093594167422022316029044744809238774402211715296305391503769087320749368803626377915392418033064620102052450237796064243714469284712936309094310466858750939877234993730445443746740366858686371684898348950023496576670227336560520957022273839988996 (-368482377198287283/100000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 12 9867790288631302170313775786221853863689108893887946696864601533191442857880587650247978170069617413904732245653011222574014489769140815135494194156771886770551178665693940068579000581 (-937681808072509826187/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 474984391913381552787764223594877392437672271930719612716304928362734914664591687628300775290884525571362496351670765333756975438608954445235375918760897718947528928459581256054092596748406657278404541113161947675669191855570428457162851380789512 (-1860751649580943023603/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 520920838233187330258167685606064802597052300593256666992541544701668583970334961002547301761996156219888175727546832924753781624459513793357534797198853799003350042388479913628091006877239805376890339292556160760941527070542126551726755851788418 (-1836756208886106954543/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 677203077677093252836920851082486425122857693116638981607533703604452098968434800743093643765317398086424745378291450274753514674431298236266440307538691496904331646127089256240949229871700685929140911362355160692397635228131245522257357898449026 (-938352195577223848347/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1352209669006325601428276847761395400161275710965387626586188256267717945289819420153970865167978260376008802006945162134485499735369239883860109049019712850026543475718622700906475614600215767832880857614720515305266146180724843180785723184910605 (-1873861802550830845089/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1906743237963001587740010483621775546673491233276580227526587322094361615090687073199936323495452784859812545053318792635450089982785214381110127100656388911574288343393899177347612859051305996536904456087492495371674819909583445288834805967409423 (-15056951015184108783/4000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 321171375517220130262589500723546267805826816266828215376071011792543220016094415537077227763534540725686629407770478518818859252823237551436090527992995989928903825088228618694926518353763947781302070961679603770116708329798571585022032919531781 (-234866832003380682561/62500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 541068295935996759665743694008339591398742316662367327527964405979629537535521611563299032526946764047998226574275067412211695951667382807072245631934354534105115685944174372867183191950292478916908044857893730299937162896728846275126598671208577 (-929694710997231626079/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 793298522527532582898443789243326334807563199036203176547212549847240629667074770114207492564483406196111262091557773540822573647700520765009150098400329932948547586529921507211066070216954213478040475313170885892123871550261502156638294392361090 (-1825385008024533213519/500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 827717901387460370137573438280321892402208631955183662601522559375748227539442668093537107395908293319011924859842513418329890817316637654877108320290021985850438706223008674509674351981214489664360657763086746541454140138971877627217278108619014 (-1873780527809044438227/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1668729504658611070966258902749364639976712474425525840453092241435142240265432709998298202575298679057535002689900571167620174634698105284836438466261667962477982903571810892654072689737951845705016070588864111678931321059272183783922010213576833 (-233311971984238299243/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1277315807195856878568149223845335938963786780035320209618930883639954041794576011612955940380690947244022647854222297815352541019253754579119413007249307760575290644493603826202951505360671331213585091679911798261103799632749942613148010480042246 (-469324711871843629281/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1340090109976733843229659191236334257824748542197983591953497466312202166009931926037018926954689140981357535377866569680228424500153150697866784180712341559091271225191212466873111182959984788535997132703510834952724793716901624172582237155741825 (-933675620430118485273/250000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 730406435522963000159905914956252512067345814549839437749285743196666235701265447894984034030894663052030533741104045792190160521013668124120861842549518847837396059691335420016172041837440711196963364388620385665555839665295967754061361520632071 (-935353610929778316621/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 571561777110840326380811612773135616684839939852187764477205193151767295935336096740482722648016488747340878865516197616878226249703359120884007796244764181100478362028477111641731960197176442617730382748685638714607923103730389361472213211508866 (-372453888174833073387/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 534715761935972086039091350751240522766028729214436092447957036287745769253928576819305562022167081648748739505093437919232659545123485973920711665105986344309007465828605352694986581393529876374815120464791558040314711247326060336006605741310081 (-372772811241679539639/100000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 301403135088349421091937853161560506251201695590184296123210894849706598666207017462764712668777916189713380166062265506056259756015433764180830571984437079863980609397188419496744377231782644722965294575188872381198228811886840463302445790785666 (-23534587323261790437/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 34023748556412181957785746011272798302873723066861174155380861908139540968948162340825583420942024786596487523684191545948365808847194902481961840260949006046013750382634276236594674572639979885437206 (-469836958584309534027/125000000000000000000:ℚ) true)))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤119) (j : Fin n) :
    Fin 119 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough119 : ∀ j : Fin 55,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h119 : j.val<119
  · let offset : Fin 55 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough119 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 119 23 4 :=
  .leaf (decodeClippedLeaf 12 2071212071649583501396976762828104585614637764386478311251721278547823052480294177662748431995715314875006351336358131648522681086705530220586033909738537452142974617034213853336993922 (-183483987167507169/50000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 119 23 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 483103194377109196368397841041091790808938647094669069281572117758391933492214559705507964521356900344045151104612621844733685870538242397701144040700043132444339394307854129975907911026648544119304845492431726862961643207480008716909478935531778 (-921755221650311341263/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1381232071590778385752924342415856567668611629257934444871520573821919742045616126322704732752689956666454114137861416948200359641660247643227392724194664631035120081990102280593471565441485968691900164363960288668944045768929862724204929138311298 (-1878310939876538381619/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895450851333193890974014426754276009544946619086319532712170164815833751319618589805294081575316963506500007864250854016097263564651290447656258712443827018413641301401193756218063111328182771739506959206225249669992643425229025284005480696402182 (-1881529351829475159969/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1392957201938507017480898416693375205182419549168066662008270490169128623189349932778498076854625132700525540255582183444465547940605261491835034784955375256665447333049906850927198281355656646387325038350403308859921600272595523816317251443654915 (-185763351501635164251/50000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 119 23 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 119 23 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 526233578732584114106686321518643083509828217435367385504392664201153148430877628480535448405275808846566910996895944886125939576580355886684008427320829842923996369995773671232829232516483352090717234614270975583760143972692048874128741351981316 (-230339718002044020261/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1310414841057279968096672449441404241234718224708297697291187697067699461334688422423925888540647096668957739842078577105635668685485063186257667494803842156255631851191593828673504860092417251730860415748575921198023819609099716546384738819420290 (-1866375165805001023659/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1701820880722208124976931022904336121235300487788445360784657724608000065219571871534595503299157157176897921152407319821630156233563947361166691904266768899491702024891425872133395862727300571596506613169254815924165383604029698959834481925538052 (-470459736818117745801/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1093594167422022316029044744809238774402211715296305391503769087320749368803626377915392418033064620102052450237796064243714469284712936309094310466858750939877234993730445443746740366858686371684898348950023496576670227336560520957022273839988996 (-368482377198287283/100000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 119 23 4 :=
  .leaf (decodeClippedLeaf 12 9867790288631302170313775786221853863689108893887946696864601533191442857880587650247978170069617413904732245653011222574014489769140815135494194156771886770551178665693940068579000581 (-937681808072509826187/250000000000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 119 23 4 :=
  .leaf (decodeClippedLeaf 16 474984391913381552787764223594877392437672271930719612716304928362734914664591687628300775290884525571362496351670765333756975438608954445235375918760897718947528928459581256054092596748406657278404541113161947675669191855570428457162851380789512 (-1860751649580943023603/500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 119 23 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 520920838233187330258167685606064802597052300593256666992541544701668583970334961002547301761996156219888175727546832924753781624459513793357534797198853799003350042388479913628091006877239805376890339292556160760941527070542126551726755851788418 (-1836756208886106954543/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 677203077677093252836920851082486425122857693116638981607533703604452098968434800743093643765317398086424745378291450274753514674431298236266440307538691496904331646127089256240949229871700685929140911362355160692397635228131245522257357898449026 (-938352195577223848347/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1352209669006325601428276847761395400161275710965387626586188256267717945289819420153970865167978260376008802006945162134485499735369239883860109049019712850026543475718622700906475614600215767832880857614720515305266146180724843180785723184910605 (-1873861802550830845089/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1906743237963001587740010483621775546673491233276580227526587322094361615090687073199936323495452784859812545053318792635450089982785214381110127100656388911574288343393899177347612859051305996536904456087492495371674819909583445288834805967409423 (-15056951015184108783/4000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 119 23 4 :=
  .split 2 false packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 119 23 4 :=
  .leaf (decodeClippedLeaf 16 321171375517220130262589500723546267805826816266828215376071011792543220016094415537077227763534540725686629407770478518818859252823237551436090527992995989928903825088228618694926518353763947781302070961679603770116708329798571585022032919531781 (-234866832003380682561/62500000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 119 23 4 :=
  .split 2 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 119 23 4 :=
  .split 1 true packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 119 23 4 :=
  .split 0 false packedTree3 packedTree10

private theorem packedTree11OK : packedTree11.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 119 23 4 :=
  .leaf (decodeClippedLeaf 16 541068295935996759665743694008339591398742316662367327527964405979629537535521611563299032526946764047998226574275067412211695951667382807072245631934354534105115685944174372867183191950292478916908044857893730299937162896728846275126598671208577 (-929694710997231626079/250000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 119 23 4 :=
  .leaf (decodeClippedLeaf 16 793298522527532582898443789243326334807563199036203176547212549847240629667074770114207492564483406196111262091557773540822573647700520765009150098400329932948547586529921507211066070216954213478040475313170885892123871550261502156638294392361090 (-1825385008024533213519/500000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 119 23 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 827717901387460370137573438280321892402208631955183662601522559375748227539442668093537107395908293319011924859842513418329890817316637654877108320290021985850438706223008674509674351981214489664360657763086746541454140138971877627217278108619014 (-1873780527809044438227/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1668729504658611070966258902749364639976712474425525840453092241435142240265432709998298202575298679057535002689900571167620174634698105284836438466261667962477982903571810892654072689737951845705016070588864111678931321059272183783922010213576833 (-233311971984238299243/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1277315807195856878568149223845335938963786780035320209618930883639954041794576011612955940380690947244022647854222297815352541019253754579119413007249307760575290644493603826202951505360671331213585091679911798261103799632749942613148010480042246 (-469324711871843629281/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1340090109976733843229659191236334257824748542197983591953497466312202166009931926037018926954689140981357535377866569680228424500153150697866784180712341559091271225191212466873111182959984788535997132703510834952724793716901624172582237155741825 (-933675620430118485273/250000000000000000000:ℚ) true)))

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 119 23 4 :=
  .split 0 false packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 119 23 4 :=
  .split 2 false packedTree12 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 119 23 4 :=
  .leaf (decodeClippedLeaf 16 730406435522963000159905914956252512067345814549839437749285743196666235701265447894984034030894663052030533741104045792190160521013668124120861842549518847837396059691335420016172041837440711196963364388620385665555839665295967754061361520632071 (-935353610929778316621/250000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 119 23 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 119 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 571561777110840326380811612773135616684839939852187764477205193151767295935336096740482722648016488747340878865516197616878226249703359120884007796244764181100478362028477111641731960197176442617730382748685638714607923103730389361472213211508866 (-372453888174833073387/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 534715761935972086039091350751240522766028729214436092447957036287745769253928576819305562022167081648748739505093437919232659545123485973920711665105986344309007465828605352694986581393529876374815120464791558040314711247326060336006605741310081 (-372772811241679539639/100000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 301403135088349421091937853161560506251201695590184296123210894849706598666207017462764712668777916189713380166062265506056259756015433764180830571984437079863980609397188419496744377231782644722965294575188872381198228811886840463302445790785666 (-23534587323261790437/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 34023748556412181957785746011272798302873723066861174155380861908139540968948162340825583420942024786596487523684191545948365808847194902481961840260949006046013750382634276236594674572639979885437206 (-469836958584309534027/125000000000000000000:ℚ) true))))

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 119 23 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 119 23 4 :=
  .split 0 true packedTree11 packedTree20

private theorem packedTree21OK : packedTree21.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 119 23 4 :=
  .split 1 false packedTree2 packedTree21

private theorem packedTree22OK : packedTree22.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree21OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree22 from rfl]
  exact packedTree22OK

private theorem numeric310Collision3S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision3S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision3S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked3




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked43

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[736925596363293964710313267654265525173114898464628443341250538700268034380162308640991675921854298516221453589089018069798904176062889856753070378144532876291056807772287740564100883274802655662522567917429986920092223031323527670337757662729968779807191158334083260261304848798336668686518492908104065455718603856085985618118025581742229602983795418134950699884015030793739992903186301141305920751314421720670773,
  354376559821373260062570229505433421691071936013899260002160917836183076263401363568214147814021211635459645825632756858180827226789657970134623307190611115426983395553993288821440588950335424313572063144991390789377363783080133834849768089161266388397577202543951484525805570416827980256329802800269132679228265779748920620170028115901974311111588230922344907080705854228268464332218779366633858938178200376362284,
  543460421407557102179425882950662506250826897244162992851994755954911550558136106248670985940884387255206204234893475507437966617261317387020789529081878334207625343652841364336769836121604710379359039785613935369085406504682203200588040701072735515528311699692268458539688679255771019323618219316929551414971649930370396071402919582116309926845749633411239395628526739920833894071196670671331984486075094913066758,
  614183886895383329029068088270434048187947701568724568840190412598745324504081021676960144393617803395801851026525828022905035190467603742981052504954370890947434743074902317046808501796623191838630823579652648746753158677482215030162840650858562172295243996328533969475546732916310909901243141417057649559792871941254507980913953715849622018691850461886740165937245223262818719321651128767676778238737790636308924,
  290296148403592477220783809811413294152463069426435515946605225861351049329170711879243128231408992065313075975042853299828764407809850925459487131759889200638918499627677652791378782974364919803404851142958857124711586328674846255790333576502005072498821334315824371715429423219995680700419653450062488191384752169613895103049541490050598329295727845153598315057538277726351808235239519404359920236901839095798885,
  814113520720589394070017539709400154423968727552517707016182643034228782778477965385205844821566617085687126892133262384604475024322355168336955288365288561199484153882977352143147259592871596684608762415029300218281227672446914661871641725498542405335230516982885749346150052605073952838022981999230060689015397468555508661702046215713443106266739762193262208458596766699640307115653269392730443608526739099995690,
  615273926197272062864033385728964737979703035271089555063929804204124162403920526461867369368221184171001374633261976642836067825137930853773095206549185659896010174599974921088394391872212836632529904772102535185326813699779414150285411626005204507193812430881018375600245741234249861422211637948609977899710689566991553496772159768151009756097300069584061860596633131900978322212184464926965016996488818055030225,
  203014551579437368979892638124267915445498157656330461711568355749017629605499298127828595659520585008247332752728053215237548879215485801921252436230136033569011726687941528969177835235596986540938061809782446441862885415642572148774451889221891975732110734583839470773900937492974981]

private def model : ClippedChartReplay 64 123 24 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 123 24 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 248359627260349084061846586709371637159006228997334715201538304650658687756957405597041578445782474947999381062340029381272209912155416571262966271017001525056387831654985291578576960538317560615104859928164195355141472386428470877463807017078913 (-45910501976931198981/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1147259181079643723821606451177256567493415763503705969642947340185073390474157151266110237076627805696357124996207555525764517562112272147910795838602922284830487983945108988737191210593149574237736795036723997782535355237100121315873691895509122 (-47075468719654856949/12500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 503032040184859185749370463835361307918573091452740810322682694995478046012587257939804872734592389867003182315060715420909168780434798188898073463335237006406882351431716747559926675304914056608841062481233679533502606812070936657545399297855617 (-74366495711132935533/20000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1726314711723343286932463521432768092319773480436733534853707552707871869847001720412817976310232421924363465962549704832468133066725294364864108579765905863352825420137198112273047652818709518315301915741845782635278603115880254370379525377618180 (-233126579665067706279/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 581710312749163903951111377043854116670844708173017190131617270337559698121324185692293546864582952421059590906032207131853849609630131681270843836471660679265440833828642638382933211746635394829213089034697101424726885346078887466420377179984001 (-1881959482539162637683/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 566253959481473864093345593300658235170216225133902623392660043570438971003100459639573034871240634832091060012302862749236151786554684550385653391816945449746687108131503011452129220663528379837854761721274714787018887971257331500497599662239873 (-932470112666952733509/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 851452907136747093653273120068397829239921498257934473016849967780522054308877561648548172853652643698216277854187053963113350779327792950652790088960144244242233549785137191782979263040138366264646307657235370904337020864050715646587147698208897 (-1869332978036808193257/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1982775767425610142493676399863892671951001522755105669226237893922923418265518377326400231738295058439642400309114616344306475734028344871363914357669359911460232931664010454809455770415189818614818878004921965518114633052202309951493342674604300 (-187322024639680305579/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1942424746929802699268236029689572556624830912765926270429037516475522292659264364177914595593764603913371971943886381852937550586522557935863889495875069103983391196308307075637598123613300314563873263844014802228101724174516199129677137589563660 (-1882203265004405444001/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 985389379963366787965201982903071848032988553281922992958614949127991434470503873947195833369411074569369824558458792269125559453310575240277345154673997644066881312452449600581602414910647132246199907716536032324892127710853091432430993372602498 (-938715777892221677091/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 839953629731000691311325098867975708346193726447150190141248304326961967385402146408116808386792668389875264657733245993280015958996548618956236183320032410885030022808444411195826417314995611165070325047752591801761775989282949397442786027511937 (-46918578794935931097/12500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 29118646714476062482484683469053705315512117031837037201590537261453369011865409342479288979273032162729373075336214140755654500063550496537648739398141688563880574564190820593229258870352249462698966036142990295749801107245039844157462440652929 (-1863882092346195765897/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1937123441033280832839594701380538563502633208670354367620573870757334912872067897489534329066180271887557145545574626199924677150077044273819485185210087390071258104240461611848969435028018541440996695835407879300032418367638990992498267130851599 (-1873354739274606997017/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1616806066973745387511924487357559407612277196281214564704046274551479779477225585830625483479401239900566901215606198215263645787151281427070507832907862878841228979507034831440028489134036685076184148160584801378955059996333948020423524150841473 (-1881063753928657328343/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 828621729906292178567775052269754616106831868146415114777070849043004932394936621499749978059372182263501244021191327756462054521625766191030410467288330753603307337221592508415688907218644341776518565465090749201090097218826657657566312531796097 (-1874136079826191102761/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1237099188865961635543799864817672981258023819603514135025366101700752709547459117788462278028860637829972458853936241514261381878187717662128025530897498960396414914973469421335845249722199502934205939111431853807737576402022124855668611801030785 (-116487917491916061327/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1172960157115512229318645424064040341992666955180338920440357848676867630312594431437462434850966123275782458905901817428103652589899929563153712750274473262492674349742454911247556718769667785387350153936892930300637809454897599831129317892518017 (-466222568130789635367/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2135442979310434421193912864626731060593813456494457147991992378842336709887744717032273352145007095177983234389386679729208087490097754188956251499337304270246185444784227602560966175164017692996582798007840421940492116347727051159683957989110036 (-1878446919415537803633/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1560803784022743546714652090292511468309954061939733654903583089507076119012395632117205877064613996199106608093728145420144250972525004962553088079788382349761178017178323772397327396687540592152137649181895791271510143089001765758129280246640769 (-234262493146133178879/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2757458547378394451594420052416328544379622759960357055627844399797808434770664067746013223195195564525946599226975892076538765687642754889544215926047114735405269823477474510383510108324906347767631334157220246552701479034784946632748324107423873 (-459733271497255839237/125000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1402800988479703060793586076634842268301526645955761587099962133227281635313241087235452414987612531409836167353069755887798373422998540170940478615958210796690326837534886316488179019252161816373828735448619047804842271229366043132472256417124630 (-1861964763687818910669/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 568608732312742267286125907599252768200002249071161629201663166144140068803102603219151668175966903658116008233254207436539602368395418088168866383230317659729360131104702917976383384138039282899251094689293304515385614171645713023823551385129089 (-1871193909709979603601/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 718107517323898748396196180308558392554096385024114795500946327811130447533090697248554460276464665540514803967462535338678004178751591295444169222253224812475213084374084516932404475245388545714048364335953367066429558940837136885163122841518340 (-75307099894323191907/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1687768665431266917096006174093333136555507540805950028991935444739196948426532453440046600037016641464340570641371838862512301237374115118984255381847195965717138956235527207384225836909269395472593510148661407146179576462040767262622212009599105 (-376326046962678944019/100000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1692267439325087768778912802353999626045458383167913902257524934866900632863998497709723143066754942079726549675687991032983012871980049967519278100433768615952736189473695217355847739969830925891214527774140184439547847907838340047385746360586370 (-941306867081371557/250000000000000000:ℚ) true))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤123) (j : Fin n) :
    Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough123 : ∀ j : Fin 59,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h123 : j.val<123
  · let offset : Fin 59 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough123 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 123 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 248359627260349084061846586709371637159006228997334715201538304650658687756957405597041578445782474947999381062340029381272209912155416571262966271017001525056387831654985291578576960538317560615104859928164195355141472386428470877463807017078913 (-45910501976931198981/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1147259181079643723821606451177256567493415763503705969642947340185073390474157151266110237076627805696357124996207555525764517562112272147910795838602922284830487983945108988737191210593149574237736795036723997782535355237100121315873691895509122 (-47075468719654856949/12500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 123 24 4 :=
  .leaf (decodeClippedLeaf 16 503032040184859185749370463835361307918573091452740810322682694995478046012587257939804872734592389867003182315060715420909168780434798188898073463335237006406882351431716747559926675304914056608841062481233679533502606812070936657545399297855617 (-74366495711132935533/20000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 123 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1726314711723343286932463521432768092319773480436733534853707552707871869847001720412817976310232421924363465962549704832468133066725294364864108579765905863352825420137198112273047652818709518315301915741845782635278603115880254370379525377618180 (-233126579665067706279/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 581710312749163903951111377043854116670844708173017190131617270337559698121324185692293546864582952421059590906032207131853849609630131681270843836471660679265440833828642638382933211746635394829213089034697101424726885346078887466420377179984001 (-1881959482539162637683/500000000000000000000:ℚ) true))

private theorem packedTree2OK : packedTree2.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 123 24 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 566253959481473864093345593300658235170216225133902623392660043570438971003100459639573034871240634832091060012302862749236151786554684550385653391816945449746687108131503011452129220663528379837854761721274714787018887971257331500497599662239873 (-932470112666952733509/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 851452907136747093653273120068397829239921498257934473016849967780522054308877561648548172853652643698216277854187053963113350779327792950652790088960144244242233549785137191782979263040138366264646307657235370904337020864050715646587147698208897 (-1869332978036808193257/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1982775767425610142493676399863892671951001522755105669226237893922923418265518377326400231738295058439642400309114616344306475734028344871363914357669359911460232931664010454809455770415189818614818878004921965518114633052202309951493342674604300 (-187322024639680305579/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1942424746929802699268236029689572556624830912765926270429037516475522292659264364177914595593764603913371971943886381852937550586522557935863889495875069103983391196308307075637598123613300314563873263844014802228101724174516199129677137589563660 (-1882203265004405444001/500000000000000000000:ℚ) true))))

private theorem packedTree3OK : packedTree3.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 123 24 4 :=
  .leaf (decodeClippedLeaf 16 985389379963366787965201982903071848032988553281922992958614949127991434470503873947195833369411074569369824558458792269125559453310575240277345154673997644066881312452449600581602414910647132246199907716536032324892127710853091432430993372602498 (-938715777892221677091/250000000000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 123 24 4 :=
  .split 1 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 123 24 4 :=
  .split 2 true packedTree2 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 123 24 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 839953629731000691311325098867975708346193726447150190141248304326961967385402146408116808386792668389875264657733245993280015958996548618956236183320032410885030022808444411195826417314995611165070325047752591801761775989282949397442786027511937 (-46918578794935931097/12500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 29118646714476062482484683469053705315512117031837037201590537261453369011865409342479288979273032162729373075336214140755654500063550496537648739398141688563880574564190820593229258870352249462698966036142990295749801107245039844157462440652929 (-1863882092346195765897/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1937123441033280832839594701380538563502633208670354367620573870757334912872067897489534329066180271887557145545574626199924677150077044273819485185210087390071258104240461611848969435028018541440996695835407879300032418367638990992498267130851599 (-1873354739274606997017/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1616806066973745387511924487357559407612277196281214564704046274551479779477225585830625483479401239900566901215606198215263645787151281427070507832907862878841228979507034831440028489134036685076184148160584801378955059996333948020423524150841473 (-1881063753928657328343/500000000000000000000:ℚ) true))))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 123 24 4 :=
  .leaf (decodeClippedLeaf 16 828621729906292178567775052269754616106831868146415114777070849043004932394936621499749978059372182263501244021191327756462054521625766191030410467288330753603307337221592508415688907218644341776518565465090749201090097218826657657566312531796097 (-1874136079826191102761/500000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 123 24 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 123 24 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1237099188865961635543799864817672981258023819603514135025366101700752709547459117788462278028860637829972458853936241514261381878187717662128025530897498960396414914973469421335845249722199502934205939111431853807737576402022124855668611801030785 (-116487917491916061327/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1172960157115512229318645424064040341992666955180338920440357848676867630312594431437462434850966123275782458905901817428103652589899929563153712750274473262492674349742454911247556718769667785387350153936892930300637809454897599831129317892518017 (-466222568130789635367/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2135442979310434421193912864626731060593813456494457147991992378842336709887744717032273352145007095177983234389386679729208087490097754188956251499337304270246185444784227602560966175164017692996582798007840421940492116347727051159683957989110036 (-1878446919415537803633/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1560803784022743546714652090292511468309954061939733654903583089507076119012395632117205877064613996199106608093728145420144250972525004962553088079788382349761178017178323772397327396687540592152137649181895791271510143089001765758129280246640769 (-234262493146133178879/62500000000000000000:ℚ) true))

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 123 24 4 :=
  .leaf (decodeClippedLeaf 16 2757458547378394451594420052416328544379622759960357055627844399797808434770664067746013223195195564525946599226975892076538765687642754889544215926047114735405269823477474510383510108324906347767631334157220246552701479034784946632748324107423873 (-459733271497255839237/125000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 123 24 4 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 123 24 4 :=
  .split 2 true packedTree9 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 123 24 4 :=
  .split 0 true packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 123 24 4 :=
  .split 2 false packedTree1 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 123 24 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1402800988479703060793586076634842268301526645955761587099962133227281635313241087235452414987612531409836167353069755887798373422998540170940478615958210796690326837534886316488179019252161816373828735448619047804842271229366043132472256417124630 (-1861964763687818910669/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 568608732312742267286125907599252768200002249071161629201663166144140068803102603219151668175966903658116008233254207436539602368395418088168866383230317659729360131104702917976383384138039282899251094689293304515385614171645713023823551385129089 (-1871193909709979603601/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 718107517323898748396196180308558392554096385024114795500946327811130447533090697248554460276464665540514803967462535338678004178751591295444169222253224812475213084374084516932404475245388545714048364335953367066429558940837136885163122841518340 (-75307099894323191907/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1687768665431266917096006174093333136555507540805950028991935444739196948426532453440046600037016641464340570641371838862512301237374115118984255381847195965717138956235527207384225836909269395472593510148661407146179576462040767262622212009599105 (-376326046962678944019/100000000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 123 24 4 :=
  .split 1 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 123 24 4 :=
  .split 0 false packedTree0 packedTree17

private theorem packedTree18OK : packedTree18.check model ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 123 24 4 :=
  .leaf (decodeClippedLeaf 16 1692267439325087768778912802353999626045458383167913902257524934866900632863998497709723143066754942079726549675687991032983012871980049967519278100433768615952736189473695217355847739969830925891214527774140184439547847907838340047385746360586370 (-941306867081371557/250000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 123 24 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree20 from rfl]
  exact packedTree20OK

private theorem numeric310Collision43S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision43S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision43S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked43




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked0

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def model : ClippedChartReplay 64 43 6 0 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) 888646919195713591905450936961080122006894590585856599334787485919864069884819903959474466506999397014079889121548874468798724458934573978228401208289273585768495161960543542037109010297425445326930890218589683892011049366918167085231905453029058506097309760990352899701874173622452597846260116617923661720666205063228414578789017584402010850334276276992425753056467074863377259451376138405352989418685004555389006929576928411237580086780497575181384873193081167786298061153002909647748189517093793062443274230559582270428586163713795902830676227215200544470147691961412733382565114204977935670352350790904041639468780433801221737987700487801535088011388570351994814162056645818815276819656050886253750795031713345796330115582982913447375900429170579108571367722477105192317665039380303625595995436626503959089175849209972994572190873246044710072955827637441091006179850536752114319653820923307208494602753442179658885319295579062734052891834858584090139602770870156285829517804332571954494984256897376736993320201068957916383569614993319980018831055501507926122006489951233358657713355682066916040577913444165575 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(3132069/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(42867897/100000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(3132069/12500000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(6749121/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3313174358823/5000000000000:ℚ),(40733677/100000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4109432758823/5000000000000:ℚ),(42867897/100000000:ℚ),(23741399/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def tree : ClippedChartTree 43 6 0 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 12 370476865322484097836974560624326110998607057643428556651649398212281655158715017798371060192542352141228205790043009733198441924934919637047736731310445258591430078066551638621847808 (-18596585226357121611/5000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 120386417044303068638208393182214096087275919130689301460456198344818297686440397100413284559528294412502029321683375380736422811206839457341591432626451011075308501929973266023394927795528276026273417708594084512553275709325672634554343162282240 (-187372337009398623/50000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 83757346760885814418407622722107104202963550130340433728992059843071567336412861676301713427916910928992422298925085227946232255121574112121794576516600739695164698679836514534071891696714888873328729041032192644652649234928562059773157501206784 (-7351761679742492913/1953125000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 432325561203583016211493681564450441773337740924982817687629360289218948663847467994757471663076719697599205478858171015814471075864910997366893128057944820180954209070585486003496150525392276533097704853655004652901118872286201914666263018426624 (-1800556921981001321523/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 15 128392678380435657472500726336723773294942852955637629773119614506766711962745338994742025775310861361520381374097103117703318394692141219391080061274306346945533413874135186993376357445959217633931032114348319412743673895709880448 (-29347538220297147081/7812500000000000000:ℚ) true))))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 108892375071763933450317298287295039612014415361115594042595795592883528150799633375753751471574244213575558103225534109826596584133483323606815000801593245822246325768753089526403488719408508597905046081832613313463585861999984506048861919228033 (-1872964386655845076929/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 107444191734053945044514040421570980291403072997888180403898555864361939819468854161567496578030244330969958794020526555804876759652751724085326813861972323053727435022006135278727274527288859468729314023371377834964951713785459129647515603730944 (-470282271214668612021/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 277025551541956504560458609037550583530965957048912869336568897989114185191703799042750063014541808771236717785677528912669789982683558204244642231520040142809977755769682045591315358216414381335359434957429755796252286705202122522214699635151108 (-233278918136502903159/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 15 104793119024664128372774302716945695671403243289757351501076088642239389790056008854001059015299780925406944590952606667990950645039683834983207927604347416699841694665423993755012064476067788597187221144575986236705544106760057092 (-1878281912238370269381/500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 15 19407153171287048415439833762929155246554486716421927043811918772550817411489681318566329932418297695049497121381837560972999968957653996582605546773795528032537835191635499273572087967046994623492582063270975174126423214720237829 (-1881272039841803337303/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 189411201948063021561555515531953293274970955356634554136917333601889414792079875501002189223908422707748854619198637114607935474547818676123291883025768819635907382138428191599706684898335399533577674500648140771042465049711117686516322284970114 (-376050203173861132233/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 516407089729145523970432797046185761656295354552110631538765861022020293786488685256560661037717572227340546069508743537403591227371763210131681359115637963355432171634772535854948612 (-940275986037177988599/250000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

private theorem numeric310Collision0S0 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision0S0 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model.core.signs i (model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Collision0S0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j


end HlawkaSchatten.MiddlePrimal.Checked0



open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal


theorem solution :
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,true],![false,true,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,true],![true,true,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked105.physical310Collision105S0Grouped4Support16 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked3.physical310Collision3S0Grouped4Support16 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked43.physical310Collision43S0Grouped4Support16 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked0.physical310Collision0S0 p hpL hpU X ordered

#print axioms solution
